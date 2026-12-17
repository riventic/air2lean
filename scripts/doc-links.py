#!/usr/bin/env python3
"""Every documentation link and anchor resolves (scripts/preflight.sh).

  doc-links.py [--root R]   exit 1 and list each broken link, else print a count

Checks, over the tracked files of the checkout (`git ls-files`):

- Markdown: each relative link, image and reference definition names a file or directory that
  exists, and a `#anchor` on a Markdown target (or on the page itself) names one of its headings
  or an explicit `<a id=...>`/`<a name=...>`. Links inside code spans and fenced blocks are text,
  not links. Register files (assurance/register/<ID>.md) are rendered into ROADMAP.md and
  remaining-acceptance.md at the repository root (scripts/register.py), so their links resolve
  from the root.
- Every other text file (scripts, workflows, assurance data, Lean and Zig sources): a mention of
  `docs/<page>.md` names an existing page, and `<page>.md#anchor` names a heading of that page
  (a bare page name resolves next to the mentioning file, then at the root, then in docs/).
  Unit tests (`test_*.py`) are skipped: they build synthetic trees with invented paths. So are
  release records (assurance/releases/): they list the files of the revision they record.

The whole-tree generated files (assurance/generated.json, docs/ci.md#whole-tree-generated-files)
are not committed: a link to one counts as resolved, its anchors are not checked.
Anchors follow GitHub's heading slugs: lower case, punctuation other than `-` and `_` removed,
spaces to `-`, and `-1`, `-2`, ... for repeated headings; links match them case-insensitively.
External URLs are not fetched.
"""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent.parent
REGISTER_DIR = 'assurance/register/'
RELEASES_DIR = 'assurance/releases/'
MENTION_SUFFIXES = {'.py', '.sh', '.lean', '.zig', '.json', '.yml', '.yaml', '.toml', '.tsv', '.txt', '.c', '.h'}

_spec = importlib.util.spec_from_file_location('air2lean_generated', Path(__file__).with_name('generated.py'))
generated = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(generated)

# [text](target "title"): text may wrap onto the next line; target may hold one level of parentheses.
LINK = re.compile(r'\[(?:[^\[\]]|\[[^\[\]]*\])*\]\(\s*(?:<([^>\n]+)>|((?:[^()\s]|\([^()\s]*\))+))'
                  r'(?:\s+(?:"[^"\n]*"|\'[^\'\n]*\'|\([^)\n]*\)))?\s*\)')
REFDEF = re.compile(r'^ {0,3}\[[^\]\n]+\]:\s*<?(\S+?)>?(?:\s|$)', re.M)
HEADING = re.compile(r'^ {0,3}(#{1,6})\s+(.*?)(?:\s+#+)?\s*$')
FENCE = re.compile(r'^ {0,3}(`{3,}|~{3,})')
CODE_SPAN = re.compile(r'(`+)(?!`).*?(?<!`)\1(?!`)', re.S)
HTML_ANCHOR = re.compile(r'<a\s+(?:id|name)\s*=\s*"([^"]+)"', re.I)
DOC_MENTION = re.compile(r'(?<![\w/.-])(docs/[\w./-]+\.md)\b')
ANCHOR_MENTION = re.compile(r'(?<![\w/.-])((?:[\w.-]+/)*[\w.-]+\.md)#([\w-]+)')
SCHEME = re.compile(r'^[a-z][a-z0-9+.-]*:', re.I)


def slug(heading):
    """GitHub's anchor for a heading's text (before de-duplication)."""
    parts = re.split(r'(`+)(?!`)(.*?)(?<!`)\1(?!`)', heading)
    text = ''
    for i in range(0, len(parts), 3):  # prose, then (fence, code) pairs
        prose = re.sub(r'!?\[([^\]]*)\]\([^)]*\)', r'\1', parts[i])
        prose = re.sub(r'<[^>]+>', '', prose)
        text += re.sub(r'(?<!\w)_+|_+(?!\w)', '', prose)  # emphasis underscores
        if i + 2 < len(parts):
            text += parts[i + 2]
    text = re.sub(r'[^\w\- ]', '', text.strip().lower())
    return text.replace(' ', '-')


def blank_spans(text):
    """The text with code spans blanked, line numbers kept."""
    return CODE_SPAN.sub(lambda m: re.sub(r'[^\n]', ' ', m.group(0)), text)


def blank_fences(text):
    """The text with fenced blocks blanked, line numbers kept."""
    out, fence = [], None
    for line in text.split('\n'):
        m = FENCE.match(line)
        if fence is None and m:
            fence = m.group(1)
            out.append('')
        elif fence is not None:
            if m and m.group(1)[0] == fence[0] and len(m.group(1)) >= len(fence) \
                    and not line.strip()[len(m.group(1)):]:
                fence = None
            out.append('')
        else:
            out.append(line)
    return '\n'.join(out)


def git_env():
    """The environment without GIT_* overrides (a hook's GIT_DIR must not redirect the listing)."""
    return {k: v for k, v in os.environ.items() if not k.startswith('GIT_')}


class Tree:
    def __init__(self, root):
        self.root = root = root.resolve()
        listed = subprocess.run(['git', 'ls-files', '-z'], cwd=root, capture_output=True, check=True,
                                env=git_env())
        self.files = [f for f in listed.stdout.decode().split('\0') if f]
        self.generated = generated.paths(root)
        self.blanked = {}
        self.anchor_cache = {}
        self.problems = []

    def rel(self, path):
        try:
            return path.relative_to(self.root).as_posix()
        except ValueError:
            return None

    def text(self, path):
        if path not in self.blanked:
            self.blanked[path] = blank_fences(path.read_text(encoding='utf-8', errors='replace'))
        return self.blanked[path]

    def anchors(self, path):
        if path not in self.anchor_cache:
            found, seen = set(), {}
            for line in self.text(path).split('\n'):
                found.update(a.lower() for a in HTML_ANCHOR.findall(line))
                m = HEADING.match(line)
                if m:
                    base = slug(m.group(2))
                    n = seen.get(base, 0)
                    seen[base] = n + 1
                    found.add(base if n == 0 else '%s-%d' % (base, n))
            self.anchor_cache[path] = found
        return self.anchor_cache[path]

    def report(self, source, text, offset, target, why):
        self.problems.append('%s:%d: %s: %s' % (source, text.count('\n', 0, offset) + 1, target, why))

    def check_anchor(self, source, text, offset, target, dest, anchor):
        if dest.suffix == '.md' and dest.is_file() and anchor.lower() not in self.anchors(dest):
            self.report(source, text, offset, target, 'no heading or anchor #%s in %s' % (anchor, self.rel(dest)))

    def markdown(self, name):
        path = (self.root / name).resolve()
        text = blank_spans(self.text(path))
        base = self.root if name.startswith(REGISTER_DIR) else (self.root / name).parent
        targets = [(m.start(), m.group(1) or m.group(2)) for m in LINK.finditer(text)]
        targets += [(m.start(1), m.group(1)) for m in REFDEF.finditer(text)]
        for offset, target in targets:
            if SCHEME.match(target) or target.startswith('//'):
                continue
            part, _, anchor = target.partition('#')
            part = unquote(part.split('?')[0])
            if part:
                dest = (self.root / part.lstrip('/')) if part.startswith('/') else (base / part)
                if self.rel(dest.resolve()) in self.generated:
                    continue
                if not dest.exists():
                    self.report(name, text, offset, target, 'no such file')
                    continue
                dest = dest.resolve()
            else:
                dest = path
            if anchor:
                self.check_anchor(name, text, offset, target, dest, unquote(anchor))

    def mentions(self, name):
        try:
            text = (self.root / name).read_text(encoding='utf-8')
        except (UnicodeDecodeError, OSError):
            return
        if '.md' not in text:
            return
        for m in DOC_MENTION.finditer(text):
            if m.group(1) not in self.generated and not (self.root / m.group(1)).is_file():
                self.report(name, text, m.start(1), m.group(1), 'no such file')
        here = (self.root / name).parent
        for m in ANCHOR_MENTION.finditer(text):
            page = m.group(1)
            places = [here / page, self.root / page] + ([] if '/' in page else [self.root / 'docs' / page])
            dest = next((p for p in places if p.is_file()), None)
            if dest is not None:
                self.check_anchor(name, text, m.start(1), m.group(0), dest.resolve(), m.group(2))

    def run(self):
        for name in self.files:
            if not (self.root / name).is_file() or (self.root / name).is_symlink():
                continue  # a symlink (AGENTS.md) is checked as its target
            suffix = Path(name).suffix
            if suffix == '.md':
                self.markdown(name)
            elif suffix in MENTION_SUFFIXES and not Path(name).name.startswith('test_') \
                    and not name.startswith(RELEASES_DIR):
                self.mentions(name)
        return self.problems


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--root', type=Path, default=ROOT)
    args = ap.parse_args(argv)
    problems = Tree(args.root).run()
    for line in problems:
        print(line)
    if problems:
        print('doc-links: %d broken link(s) or anchor(s)' % len(problems), file=sys.stderr)
        return 1
    print('doc-links: every link and anchor resolves')
    return 0


if __name__ == '__main__':
    sys.exit(main())
