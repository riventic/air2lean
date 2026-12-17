#!/usr/bin/env python3
"""Summarize fsym residuals and update attempts from a captured Lean log."""
import argparse
import json
from pathlib import Path
import re
import sys


ATTEMPTS = re.compile(r'\[fsym\.prof\]\s+updates (\d+)/(\d+) attempted, (\d+) rejected, (closed|open)')


def compact(text, width=160):
    flat = ' '.join(text.split())
    return flat if len(flat) <= width else flat[:width - 1] + '…'


def describe(residual, context):
    origin = residual['origin']
    title = f"  #{residual['index']} {origin['condition']} ({origin['reason']})"
    air = origin.get('air') or {}
    if air.get('inst') is not None:
        title += f"  {air.get('locals') or '?'} %{air['inst']}"
    yield title
    for label in ('program', 'rule'):
        term = origin.get(label)
        if term:
            yield f"    {label}  {compact(term['text'])}"
    yield f"    goal  {compact(residual['goal']['text'])}"
    if context:
        yield f"    before  {compact(origin['source']['text'], 600)}"
    plans = origin.get('plans', [])
    for plan in plans[:3]:
        misses = plan['missing']
        yield f"    tried  {compact(plan['rule']['text'])}"
        for miss in misses[:3]:
            yield f"      missing  {compact(miss['atom']['text'])}"
        if len(misses) > 3:
            yield f"      … {len(misses) - 3} more missing atoms"
    if len(plans) > 3:
        yield f"    … {len(plans) - 3} more failed plans"


def summarize(lines, limit, context=False):
    reports = goals = attempted = candidates = rejected = returns = closed = 0
    for line in lines:
        match = ATTEMPTS.search(line)
        if match:
            returns += 1
            attempted += int(match[1])
            candidates += int(match[2])
            rejected += int(match[3])
            closed += int(match[4] == 'closed')
        _, prefix, payload = line.partition('fsym-report ')
        if not prefix:
            continue
        report, _ = json.JSONDecoder().raw_decode(payload)
        if report['schemaVersion'] != 1:
            raise ValueError('unsupported fsym report schema')
        if not isinstance(report.get('residuals'), list):
            raise ValueError('expected an array of fsym residuals')
        for index, residual in enumerate(report['residuals']):
            if not (isinstance(residual, dict) and type(residual.get('index')) is int
                    and residual['index'] == index and isinstance(residual.get('goal'), dict)
                    and isinstance(residual['goal'].get('text'), str)
                    and isinstance(residual.get('origin'), dict)
                    and all(isinstance(residual['origin'].get(k), str) for k in ('condition', 'reason'))):
                raise ValueError(f'invalid fsym residual at index {index}')
            if goals < limit:
                print(f'report {reports}', *describe(residual, context), sep='\n')
            goals += 1
        reports += 1
    if not reports and not returns:
        raise ValueError('no fsym reports or update traces found')
    if reports:
        print(f'{reports} reports, {goals} residuals, {max(0, goals - limit)} omitted')
    if returns:
        print(f'{closed}/{returns} traced returns closed by updates, '
              f'{attempted}/{candidates} attempted, {rejected} rejected')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('log', type=Path)
    parser.add_argument('--context', action='store_true', help='also show the target before each step')
    parser.add_argument('--limit', type=int, default=5, help='maximum goals displayed')
    args = parser.parse_args()
    if args.limit < 0:
        parser.error('--limit must be nonnegative')
    try:
        with args.log.open(encoding='utf-8') as lines:
            summarize(lines, args.limit, args.context)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        print(f'fsym-summary: {error}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
