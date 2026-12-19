"""Replay stock LLVM f80 images without invoking Zig."""
import itertools
import unittest

from f80_image import HERE, MODES, TARGETS, VERSIONS, check


class Images(unittest.TestCase):
    def test_records(self):
        for version, target, mode in itertools.product(VERSIONS, TARGETS, MODES):
            with self.subTest(version=version, target=target, mode=mode):
                path = HERE / "f80" / version / f"{target}-{mode}.txt"
                check(path.read_text(), version, target, mode)

    def test_only_padding_can_vary(self):
        for target, stride in (("x86_64-linux", 10), ("aarch64-macos", 16)):
            path = HERE / "f80" / "0.17.1" / f"{target}-Debug.txt"
            lines = path.read_text().splitlines()
            row = next(i for i, line in enumerate(lines) if line.startswith("image f80x2[1] "))
            fields = lines[row].split()
            for offset in range(32):
                with self.subTest(target=target, offset=offset):
                    mutated = fields.copy()
                    mutated[4 + offset] = f"{int(mutated[4 + offset], 16) ^ 1:02x}"
                    lines[row] = " ".join(mutated)
                    args = ("\n".join(lines), "0.17.1", target, "Debug")
                    if offset < 10 or stride <= offset < stride + 10:
                        self.assertRaisesRegex(ValueError, "lane", check, *args)
                    else:
                        check(*args)

    def test_metadata_layout_and_extent(self):
        path = HERE / "f80" / "0.17.1" / "aarch64-macos-Debug.txt"
        text = path.read_text()
        for original, wrong in (("meta mode debug", "meta mode safe"),
                                ("f80x2 32 8", "f80x2 32 32"),
                                ("f80x2 32 8", "f80x2 20 8"),
                                ("f80x2 32 8", "f80x2 32 8 00")):
            with self.assertRaises(ValueError):
                check(text.replace(original, wrong), "0.17.1", "aarch64-macos", "Debug")


if __name__ == "__main__":
    unittest.main()
