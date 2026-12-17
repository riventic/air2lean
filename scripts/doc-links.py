#!/usr/bin/env python3
"""Every documentation link and anchor resolves (scripts/preflight.sh).

  doc-links.py [--root R]   exit 1 and list each broken link, else print a count

Checks, over the tracked files of the checkout (`git ls-files`):

- Markdown: each relative link, image and reference definition names a file or directory that
  exists, and a `#anchor` on a Markdown target (or on the page itself) names one of its headings
  or an explicit `<a id=...>`/`<a name=...>`. Links inside code spans and fenced blocks are text,
  not links. Register files (assurance/register/<ID>.md) are rendered into ROADMAP.md and
  remaining-acceptance.md (scripts/register.py), so their links resolve from the repository root.
- Every other text file (scripts, workflows, assurance data, Lean and Zig sources): a mention of
  `docs/<page>.md` names an existing page, and `<page>.md#anchor` names a heading of that page.
  Unit tests (`test_*.py`) are skipped: they build synthetic trees with invented paths.

The whole-tree generated files (assurance/generated.json, docs/ci.md#whole-tree-generated-files)
are not committed: a link to one counts as resolved, its anchors are not checked.
Anchors follow GitHub's heading slugs: lower case, punctuation other than `-` and `_` removed,
spaces to `-`, and `-1`, `-2`, ... for repeated headings.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent.parent
REGISTER_DIR = 'assurance/register/'
MENTION_SUFFIXES = {'.py', '.sh', '.lean', '.zig', '.json', '.yml', '.yaml', '.toml', '.tsv', '.txt', '.c', '.h'}

LINK = re.compile(r'\[(?:[^\[\]\n]|\[[^\]\n]*\])*\]\(\s*<?([^)\s>]+)>?(?:\s+"[^"]*")?\s*\)')
REFDEF = re.compile(r'^ {0,3}\[[^\]\n]+\]:\s*<?(\S+?)>?(?:\s|$)', re.M)
HEADING = re.compile(r'^ {0,3}(#{1,6})\s+(.*?)(?:\s+#+)?\s*$')
FENCE = re.compile(r'^ {0,3}(```|~~~)')
HTML_ANCHOR = re.compile(r'<a\s+(?:id|name)\s*=\s*"([^"]+)"', re.I)
DOC_MENTION = re.compile(r'(?<![\w/.-])(docs/[\w./-]+\.md)\b')
ANCHOR_MENTION = re.compile(r'(?<![\w/.-])((?:[\w.-]+/)*[\w.-]+\.md)#([\w-]+)')
SCHEME = re.compile(r'^[a-z][a-z0-9+.-]*:', re.I)


def slug(heading):
    """GitHub's anchor for a heading's text (before de-duplication)."""
    text = re.sub(r'`([^`]*)`', r'\1', heading)
    text = re.sub(r'!?\[([^\]]*)\]\([^)]*\)', r'\1', text)
    text = re.sub(r'<[^>]+>', '', text)
    text = re.sub(r'(\*+|(?<!\w)_+|_+(?!\w))', '', text)
    text = re.sub(r'[^\w\- ]', '', text.strip().lower())
    return text.replace(' ', '-')


def blank_code(text):
    """The text with fenced blocks and code spans blanked, line numbers kept."""
    out, fence = [], False
    for line in text.split('\n'):
        if FENCE.match(line):
            fence = not fence
            out.append('')
        else:
            out.append('' if fence else re.sub(r'`[^`\n]*`', lambda m: ' ' * len(m.group(0)), line))
    return '\n'.join(out)


class Tree:
    def __init__(self, root):
        self.root = root = root.resolve()
        listed = subprocess.run(['git', 'ls-files', '-z'], cwd=root, capture_output=True, check=True)
        self.files = [f for f in listed.stdout.decode().split('\0') if f]
        generated = json.loads((root / 'assurance/generated.json').read_text(encoding='utf-8'))
        self.generated = {p for group in generated['groups'] for p in group['paths']}
        self.anchor_cache = {}
        self.problems = []

    def rel(self, path):
        try:
            return path.relative_to(self.root).as_posix()
        except ValueError:
            return None

    def anchors(self, path):
        if path not in self.anchor_cache:
            found, seen, fence = set(), {}, False
            for line in path.read_text(encoding='utf-8', errors='replace').split('\n'):
                if FENCE.match(line):
                    fence = not fence
                    continue
                if fence:
                    continue
                found.update(HTML_ANCHOR.findall(line))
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
        if dest.suffix == '.md' and dest.is_file() and anchor not in self.anchors(dest):
            self.report(source, text, offset, target, 'no heading or anchor #%s in %s' % (anchor, self.rel(dest)))

    def markdown(self, name):
        path = self.root / name
        text = blank_code(path.read_text(encoding='utf-8', errors='replace'))
        base = self.root if name.startswith(REGISTER_DIR) else path.parent
        for rx in (LINK, REFDEF):
            for m in rx.finditer(text):
                target = m.group(1)
                if SCHEME.match(target) or target.startswith('//'):
                    continue
                part, _, anchor = unquote(target).partition('#')
                part = part.split('?')[0]
                if part:
                    dest = (self.root / part.lstrip('/')) if part.startswith('/') else (base / part)
                    dest = Path(*[p for p in dest.parts if p != '.'])
                    rel = self.rel(dest.resolve())
                    if rel in self.generated:
                        continue
                    if not dest.exists():
                        self.report(name, text, m.start(1), target, 'no such file')
                        continue
                else:
                    dest = path
                if anchor:
                    self.check_anchor(name, text, m.start(1), target, dest.resolve(), anchor)

    def mentions(self, name):
        try:
            text = (self.root / name).read_text(encoding='utf-8')
        except (UnicodeDecodeError, OSError):
            return
        for m in DOC_MENTION.finditer(text):
            if m.group(1) not in self.generated and not (self.root / m.group(1)).is_file():
                self.report(name, text, m.start(1), m.group(1), 'no such file')
        for m in ANCHOR_MENTION.finditer(text):
            page = m.group(1)
            dest = self.root / page if page.startswith('docs/') else self.root / 'docs' / page
            if not dest.is_file() and page not in self.generated:
                dest = self.root / page
            if dest.is_file():
                self.check_anchor(name, text, m.start(1), m.group(0), dest, m.group(2))

    def run(self):
        for name in self.files:
            if not (self.root / name).is_file():
                continue
            suffix = Path(name).suffix
            if suffix == '.md':
                self.markdown(name)
            elif suffix in MENTION_SUFFIXES and not Path(name).name.startswith('test_'):
                self.mentions(name)
        return self.problems


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--root', type=Path, default=ROOT)
    args = ap.parse_args(argv)
    problems = Tree(args.root.resolve()).run()
    for line in problems:
        print(line)
    if problems:
        print('doc-links: %d broken link(s) or anchor(s)' % len(problems), file=sys.stderr)
        return 1
    print('doc-links: every link and anchor resolves')
    return 0


if __name__ == '__main__':
    sys.exit(main())
