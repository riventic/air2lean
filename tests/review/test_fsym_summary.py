"""Compact diagnostic output for mixed Lean build logs."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import runpy
import unittest


summarize = runpy.run_path(str(Path(__file__).resolve().parents[2] /
                               'scripts/fsym-summary.py'))['summarize']


class Summary(unittest.TestCase):
    def test_plans_and_limit(self):
        plan = dict(rule=dict(text='store'), missing=[dict(atom=dict(text='owned p'))])
        origin = dict(condition='program', reason='no_rule', plans=[plan], source=dict(text='P c Q'),
                      air=dict(inst=0, locals='Foo.Locals'))
        residual = dict(index=0, goal=dict(text='x\n  < n'), origin=origin)
        line = 'info: fsym-report ' + json.dumps(dict(schemaVersion=1, residuals=[residual]))
        with redirect_stdout(StringIO()) as out:
            summarize([line, line], 1, context=True)
        self.assertIn('before  P c Q', out.getvalue())
        self.assertIn('Foo.Locals %0', out.getvalue())
        self.assertIn('goal  x < n', out.getvalue())
        self.assertEqual(out.getvalue().count('missing  owned p'), 1)
        self.assertIn('2 reports, 2 residuals, 1 omitted', out.getvalue())

    def test_counts_only_still_checks_residuals(self):
        for residuals in ('oops', {}, [None], [{}], [dict(index=0, goal={}, origin={})]):
            line = 'fsym-report ' + json.dumps(dict(schemaVersion=1, residuals=residuals))
            with self.subTest(residuals=residuals), self.assertRaises(ValueError):
                summarize([line], 0)

    def test_traces(self):
        with redirect_stdout(StringIO()) as out:
            summarize(['[fsym.prof] updates 1/4 attempted, 0 rejected, closed',
                       '  [fsym.prof] updates 3/3 attempted, 2 rejected, open'], 0)
        self.assertIn('1/2 traced returns closed by updates, 4/7 attempted, 2 rejected', out.getvalue())

    def test_no_evidence(self):
        for line in ['build failed', 'fsym-report {', 'fsym-report {"schemaVersion":2}']:
            with self.assertRaises(ValueError):
                summarize([line], 5)


if __name__ == '__main__':
    unittest.main()
