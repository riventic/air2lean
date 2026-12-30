import Rows
import Crc32.Gen

/-! The generated accelerated checksums on `rows.txt` (`tests/roadmap/asm-semantics/Rows.lean`). -/

def main : IO UInt32 := Rows.main [
  ("crc32Hard", Rows.Fn.run Crc32.crc32Hard), ("crc32cHard", Rows.Fn.run Crc32.crc32cHard)]
  "tests/roadmap/asm-crc32/rows.txt"
