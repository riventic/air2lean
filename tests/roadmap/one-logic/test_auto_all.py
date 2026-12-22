"""Verify that the single public proof import exposes every library rule."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


class AutoAll(unittest.TestCase):
    def test_all_rule_modules_reachable(self):
        rule = re.compile(r"^\s*(?:@\[|attribute \[)[^\]]*\bfsym(?:_\w+)?\b", re.M)
        seen, todo = set(), ["ZigLean.Sep.Fsym.AutoAll"]
        while todo:
            path = ROOT / (todo.pop().replace(".", "/") + ".lean")
            if path not in seen and path.is_file():
                seen.add(path)
                todo.extend(re.findall(r"^import\s+(\S+)", path.read_text(), re.M))
        missing = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "ZigLean").rglob("*.lean")
                         if p not in seen and rule.search(p.read_text()))
        self.assertEqual(missing, [], "Fsym/AutoAll does not import these fsym rules")


if __name__ == "__main__":
    unittest.main()
