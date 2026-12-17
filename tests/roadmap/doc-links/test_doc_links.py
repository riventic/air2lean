"""scripts/doc-links.py: Markdown links and anchors, register links, and doc mentions in other files."""
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location('doc_links', ROOT / 'scripts/doc-links.py')
dl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dl)

GENERATED = {'schema': 'air2lean-generated/1',
             'groups': [{'name': 'premise-index', 'paths': ['docs/premise-index.md']}]}


class DocLinks(unittest.TestCase):
    def tree(self, files):
        """A git repository holding FILES (path -> text) and returns the checker's problems."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        files = dict(files)
        files.setdefault('assurance/generated.json', json.dumps(GENERATED))
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding='utf-8')
        subprocess.run(['git', 'init', '-q'], cwd=root, check=True, env=dl.git_env())
        subprocess.run(['git', 'add', '-A'], cwd=root, check=True, env=dl.git_env())
        return dl.Tree(root).run()

    def test_resolved_links_pass(self):
        problems = self.tree({
            'README.md': '[guide](docs/guide.md#first-steps) [self](#readme) [dir](docs/) '
                         '[web](https://example.org/x#y) [index](docs/premise-index.md#anything)\n# Readme\n',
            'docs/guide.md': '# Guide\n\n## First steps\n\n[back](../README.md)\n',
        })
        self.assertEqual(problems, [])

    def test_missing_file_and_anchor(self):
        problems = self.tree({
            'README.md': '# Top\n\n[a](docs/gone.md)\n[b](docs/guide.md#nowhere)\n',
            'docs/guide.md': '# Guide\n',
        })
        self.assertEqual(len(problems), 2)
        self.assertIn('README.md:3: docs/gone.md: no such file', problems[0])
        self.assertIn('no heading or anchor #nowhere in docs/guide.md', problems[1])

    def test_slugs_duplicates_and_html_anchors(self):
        problems = self.tree({
            'a.md': '# Top\n\n## `Foo.bar` (P01): x/y\n\n## Notes\n\n## Notes\n\n<a id="abc-01"></a>\n\n'
                    '[1](#foobar-p01-xy) [2](#notes-1) [3](#abc-01) [4](#notes-2)\n',
        })
        self.assertEqual(len(problems), 1)
        self.assertIn('#notes-2', problems[0])

    def test_code_spans_in_headings_keep_underscores(self):
        problems = self.tree({
            'a.md': '# A\n\n## `_start` and _emphasis_\n\n## `__init__` fn\n\n'
                    '[1](#_start-and-emphasis) [2](#__init__-fn) [3](#Start-And-Emphasis)\n',
        })
        self.assertEqual(len(problems), 1)
        self.assertIn('#Start-And-Emphasis', problems[0])

    def test_link_forms(self):
        problems = self.tree({
            'f_(b).md': '# F\n',
            'a.md': "# A\n\n[p](f_(b).md) [t](a.md 'title') [wrapped\ntext](gone.md) [c](<f_(b).md#F>)\n",
        })
        self.assertEqual(len(problems), 1)
        self.assertIn('gone.md: no such file', problems[0])

    def test_code_is_not_a_link(self):
        problems = self.tree({
            'a.md': '# A\n\n`[x](missing.md)`\n\n``a `b` [z](missing.md)``\n\n'
                    '````\n```\n[y](missing.md)\n```\n````\n\n## After\n\n[ok](#after)\n',
        })
        self.assertEqual(problems, [])

    def test_register_links_resolve_from_the_root(self):
        problems = self.tree({
            'docs/page.md': '# Page\n',
            'assurance/register/T01.md': 'id: T01\n---\n[page](docs/page.md#page) [bad](../../docs/page.md)\n',
        })
        self.assertEqual(len(problems), 1)
        self.assertIn('../../docs/page.md', problems[0])

    def test_mentions_in_other_files(self):
        problems = self.tree({
            'docs/ci.md': '# CI\n\n## Full build\n',
            'scripts/x.py': '# see docs/ci.md#full-build and docs/ci.md#gone and docs/missing.md\n',
            'tests/roadmap/x/test_x.py': '# docs/invented.md is a synthetic fixture path\n',
            'assurance/releases/abc.json': '{"files": ["docs/deleted-since.md"]}\n',
            'README.md': '# Read me\n',
            'scripts/README.md': '# Scripts\n',
            'scripts/y.sh': '# README.md#scripts (next to this file), ../README.md#read-me\n',
        })
        self.assertEqual(len(problems), 2, problems)
        self.assertTrue(any('docs/missing.md: no such file' in p for p in problems))
        self.assertTrue(any('#gone' in p for p in problems))


if __name__ == '__main__':
    unittest.main()
