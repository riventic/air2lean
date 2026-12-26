#!/usr/bin/env python3
"""A theorem has only the section variables its statement or an `include` mentions (an `example` has
all it uses), so a `fail_if_success` naming another fails for that. Usage: negative-scope.py [FILE...]"""
import re
import subprocess
import sys

NAME = r"(?<![\w'.`])[^\W\d][\w']*"
BOUND = re.compile(r"(?:∀|∃|\bfun\b|λ)(.*?)(?:,|=>|↦)|\b(?:intro|obtain|rcases|let|have)\b([^:=\n]*)|[({]([^():{}]*):", re.S)


def names(text):
    return set(re.findall(NAME, text))


def binders(text):  # the (names, type) of each outermost `(x y : T)` or `{x y : T}`, T of any depth
    depth, start = 0, 0
    for i, char in enumerate(text):
        if char in '({[':
            depth, start = depth + 1, i if depth == 0 else start
        elif char in ')}]':
            depth -= 1
            if depth == 0 and text[start] != '[' and ':' in text[start:i]:
                yield text[start + 1:i].split(':', 1)


def findings(source):  # [(line of the declaration, names)]
    source = re.sub(r'/-(?:(?!/-|-/).|\n)*-/|--.*', lambda m: '\n' * m[0].count('\n'), source)
    scopes, once, out = [({}, set())], set(), []
    starts = [m.start() for m in re.finditer(r'^(?=\S)', source, re.M)] + [len(source)]
    for start, end in zip(starts, starts[1:]):
        chunk = source[start:end].rstrip()
        word = chunk.split(None, 1)[0] if chunk else ''
        if word in ('namespace', 'section'):
            scopes += [({}, set()) for _ in (chunk.split()[1:] or [''])[0].split('.')]
        elif word == 'end':
            del scopes[max(1, len(scopes) - len((chunk.split()[1:] or [''])[0].split('.'))):]
        elif word == 'variable' and not chunk.endswith(' in'):
            for bound, kind in binders(chunk):
                scopes[-1][0].update({name: names(kind) for name in names(bound)})
        elif word == 'include':
            (once if chunk.endswith(' in') else scopes[-1][1]).update(names(chunk[7:].removesuffix(' in')))
        elif not chunk.endswith(' in'):
            theorem = re.match(r'(?:(?:private|protected|nonrec|@\[[^\]]*\])\s+)*(?:theorem|lemma)\s', chunk)
            split = re.search(r':=\s*(?:by\b|$)', chunk, re.M)
            if theorem and split and re.search(r'(?<!`)\bfail_if_success\b(?!`)', chunk[split.end():]):
                variables = {name: kind for scope in scopes for name, kind in scope[0].items()}
                have = names(chunk[:split.start()]) | once | {n for scope in scopes for n in scope[1]}
                for _ in variables:
                    have |= {n for name in have & variables.keys() for n in variables[name]}
                body = chunk[split.end():]
                have |= names(' '.join(group for match in BOUND.findall(body) for group in match))
                if missing := sorted(names(body) & variables.keys() - have):
                    out.append((source.count('\n', 0, start) + 1, missing))
            once = set()
    return out


def main(paths):
    command = ['git', 'grep', '-l', 'fail_if_success', '--', '*.lean']
    paths = paths or subprocess.run(command, check=True, capture_output=True, text=True).stdout.split()
    bad = [f'{path}:{line}: fail_if_success names {", ".join(missing)}, not in the statement or an include'
           for path in paths for line, missing in findings(open(path, encoding='utf-8').read())]
    print('\n'.join(bad) or f'negative-scope: {len(paths)} files ok')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
