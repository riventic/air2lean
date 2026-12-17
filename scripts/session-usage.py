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
    args = parser.parse_args()
    print(json.dumps(summarize(args.session), indent=2))
