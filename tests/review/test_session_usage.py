"""Black-box checks with synthetic transcripts. No local Claude data needed."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[2] / 'scripts/session-usage.py'


def message(mid, tokens, blocks=()):
    return json.dumps(dict(type='assistant', message=dict(
        id=mid, usage=dict(output_tokens=tokens), content=blocks))) + '\n'


class SessionUsage(unittest.TestCase):
    def test_rollup(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / 'test.jsonl'
            agents = root.with_suffix('') / 'subagents'
            agents.mkdir(parents=True)
            shell = dict(type='tool_use', name='Bash', id='one',
                         input=dict(command='sleep 3; tail private-content'))
            root.write_text(message('a', 1, [shell]) + message('a', 2, [shell]) +
                            '{"type":"system","subtype":"compact_boundary"}\n')
            (agents / 'first.meta.json').write_text(json.dumps(dict(
                description='Simple: reuse angle', spawnDepth=2)))
            (agents / 'first.jsonl').write_text(message('a', 2, [shell]) + message('b', 3))
            (agents / 'second.jsonl').write_text(message('c', 5) + '{"partial"')
            (agents / 'third.meta.json').write_text(json.dumps(dict(
                description='Improve reuse', spawnDepth=1)))
            (agents / 'third.jsonl').write_text(message('d', 7))
            output = subprocess.check_output([sys.executable, str(SCRIPT), str(root)], text=True)
            self.assertNotIn('private-content', output)
            stats = json.loads(output)
            self.assertEqual(stats['coordinator']['output_tokens'], 2)
            self.assertEqual(stats['cleanup']['output_tokens'], 3)
            self.assertEqual(stats['other']['output_tokens'], 5)
            self.assertEqual(stats['direct']['output_tokens'], 7)
            self.assertEqual(stats['total']['output_tokens'], 17)
            self.assertEqual(stats['total']['logs'], 4)
            for key in ('shell', 'sleep', 'tail', 'malformed', 'compactions'):
                self.assertEqual(stats['total'][key], 1, key)


if __name__ == '__main__':
    unittest.main()
