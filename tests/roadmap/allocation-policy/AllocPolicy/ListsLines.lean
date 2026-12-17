import AllocPolicy.ListsCases

/-! The model's lines of the generated lists cases (`check.sh`: equal to the `lists` lines of
`expected-linux.txt`). -/

namespace AllocPolicy.ListsLines

def lines : IO Unit := do
  for c in ListsCases.cases do IO.println (Lists.line c)

end AllocPolicy.ListsLines
