#!/usr/bin/env python3
"""Offline Claude Code usage by role. Pass one session JSONL, including its sibling subagents.

Counts reported usage once per assistant message ID across all logs. Cleanup is a
heuristic based on agent descriptions. Shell counts overlap and include background
commands. Neither cache reads nor summed task durations measure elapsed time.
Emits only aggregates, never commands, messages, file names or agent descriptions.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess


def snapshot(revision):
    """Read committed project totals independently of uncommitted edits and session contents."""
    import register

    if not revision.strip():
        raise ValueError('empty comparison revision')
    commit = subprocess.check_output(
        ['git', 'rev-parse', '--verify', '--end-of-options', f'{revision}^{{commit}}'],
        cwd=register.ROOT, encoding='utf-8').strip()

    def show(path):
        return subprocess.check_output(
            ['git', 'show', '--end-of-options', f'{commit}:{path}'],
            cwd=register.ROOT, encoding='utf-8')

    requirements = register.ROW.findall(show(register.ROADMAP))
    if not requirements:
        raise ValueError(f'no requirement register at {revision}')
    rows = json.loads(show('assurance/engine-ledger.json'))['rows']
    return dict(requirements=len(requirements),
                complete=sum(status == 'complete' for _, _, status, _ in requirements),
                open_engine_rows=sum(row['status'] == 'open' for row in rows),
                workaround_sites=sum(len(row['workaround_sites']) for row in rows))


ANGLE = re.compile(r'\b(reuse|simplification|efficiency|altitude)\b', re.I)
FIELDS = ('input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens', 'output_tokens')


def role(path):
    meta = path.with_suffix('.meta.json')
    try:
        info = json.loads(meta.read_bytes())
    except (FileNotFoundError, ValueError):
        return 'other'
    if not isinstance(info, dict):
        return 'other'
    if info.get('spawnDepth') == 1:
        return 'direct'
    if isinstance(info.get('spawnDepth'), int) and info['spawnDepth'] > 1 and ANGLE.search(
            str(info.get('description'))):
        return 'cleanup'
    return 'other'


def count(path, totals, seen):
    totals['logs'] += 1
    # Streaming responses can split one message across several records.
    # Keep the last usage per ID, but inspect every distinct tool block.
    messages = {}
    with path.open('rb') as stream:
        for line in stream:
            try:
                row = json.loads(line)
            except ValueError:
                totals['malformed'] += 1
                continue
            if not isinstance(row, dict):
                totals['malformed'] += 1
                continue
            if row.get('type') == 'system' and row.get('subtype') == 'compact_boundary':
                totals['compactions'] += 1
            if row.get('type') != 'assistant':
                continue
            msg = row.get('message')
            if not isinstance(msg, dict):
                totals['malformed'] += 1
                continue
            if msg.get('id') and msg.get('usage'):
                messages[msg['id']] = msg['usage']
            for block in msg.get('content') or []:
                if not isinstance(block, dict) or block.get('type') != 'tool_use':
                    continue
                if block.get('name') != 'Bash' or not block.get('id'):
                    continue
                key = ('tool', block['id'])
                if key in seen:
                    continue
                seen.add(key)
                cmd = (block.get('input') or {}).get('command') or ''
                totals['shell'] += 1
                totals['sleep'] += bool(re.search(r'\bsleep\s', cmd))
                totals['tail'] += bool(re.search(r'\btail\s', cmd))
    for mid, usage in messages.items():
        key = ('message', mid)
        if key in seen:
            continue
        seen.add(key)
        for field in FIELDS:
            totals[field] += usage.get(field) or 0


def summarize(session):
    groups = {name: Counter() for name in ('coordinator', 'direct', 'cleanup', 'other')}
    seen = set()
    count(session, groups['coordinator'], seen)
    for path in sorted((session.with_suffix('') / 'subagents').rglob('*.jsonl')):
        count(path, groups[role(path)], seen)
    groups['total'] = sum(groups.values(), Counter())
    return groups


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('session', type=Path)
    parser.add_argument('--compare', nargs=2, metavar=('BASE', 'TIP'),
                        help='include project totals at two commits, across all authors')
    args = parser.parse_args()
    result = summarize(args.session)
    if args.compare:
        try:
            result['project'] = dict(zip(('base', 'tip'), map(snapshot, args.compare)))
        except (ValueError, KeyError, subprocess.CalledProcessError) as error:
            parser.error(str(error))
    print(json.dumps(result, indent=2))
