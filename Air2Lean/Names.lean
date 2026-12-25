/-!
# Names of the source in the translated module

How the translator (`Air2Lean/Emit.lean`) spells a name of the Zig source, and how the invariant generator
(`Air2Lean/InvGen.lean`) finds a definition of the module by it: `mangleField`, with the suffix of `suffixed`
where the plain spelling is taken (`freshName`, `allocateDeclNames`), and `Spells`, which reads that back.
-/

namespace Air2Lean

/-- Identifier-shaped reserved tokens from the pinned Lean parser and core notation modules.
Contextual `nonReservedSymbol` words and the non-reserved leading words of tactic/attribute syntax are excluded. -/
def leanKeywords : List String :=
  ["def", "theorem", "lemma", "structure", "inductive", "namespace", "import", "open", "match", "matches",
   "with", "do", "let", "fun", "if", "then", "else", "end", "mutual", "partial", "where",
   "deriving", "class", "instance", "abbrev", "variable", "variables", "section", "by", "sorry",
   "have", "show", "from", "this", "suffices", "calc", "for", "in", "return", "try", "catch",
   "finally", "unsafe", "noncomputable", "macro", "syntax", "elab", "axiom", "constant",
   "forall", "exists", "Type", "Prop", "Sort", "opaque", "attribute", "set_option", "universe",
   "extends", "renaming", "hiding", "at", "private", "protected", "include", "omit",
   "export", "prelude", "initialize", "infix", "infixl", "infixr", "prefix", "postfix",
   "scoped", "local", "termination_by", "decreasing_by", "throw",
   "break", "continue", "unless", "mut", "repeat", "while", "until",
   "panic!", "unreachable!", "assert!", "debug_assert!", "termination_by?",
   "public", "meta", "nonrec", "example", "coinductive", "with_weak_namespace",
   "assert_not_exists", "assert_not_imported", "deprecated_syntax", "init_quot", "docs_to_verso",
   "deprecated_module", "unlock_limits", "builtin_initialize", "add_decl_doc", "register_tactic_tag",
   "tactic_extension", "recommended_spelling", "register_error_explanation", "notation", "macro_rules",
   "declare_syntax_cat", "elab_rules", "binder_predicate", "nomatch", "nofun", "leading_parser",
   "trailing_parser", "let_fun", "let_delayed", "let_tmp", "haveI", "letI", "partial_fixpoint",
   "coinductive_fixpoint", "inductive_fixpoint", "no_index", "inferInstanceAs", "dbg_trace", "idbg",
   "StateRefT", "show_term_elab", "match_expr", "let_expr", "throwNamedError", "throwNamedErrorAt",
   "logNamedError", "logNamedErrorAt", "logNamedWarning", "logNamedWarningAt", "register_parser_alias",
   "tactic_alt", "tactic_tag", "tactic_name", "nat_lit", "without_expected_type", "by_elab", "mod_cast",
   "include_str", "run_cmd", "run_elab", "run_meta", "seal", "unseal", "unif_hint",
   "max_prec", "eval_prec", "eval_prio", "s!", "f!", "println!", "show_term", "by?",
   "set_library_suggestions", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl",
   "builtin_simproc", "builtin_dsimproc", "builtin_simproc_decl", "builtin_dsimproc_decl",
   "cbv_simproc", "cbv_simproc_decl", "builtin_cbv_simproc", "builtin_cbv_simproc_decl", "cbv_eval",
   "norm_cast_add_elim", "declare_simp_like_tactic", "register_try?_tactic", "grind_annotated",
   "grind_propagator", "builtin_grind_propagator", "declare_bitwise_uint_theorems",
   "declare_uint_theorems", "declare_bitwise_int_theorems", "declare_int_theorems",
   "register_sym_simp", "register_sym_dsimp"]

/-- Quote identifiers that Zig permits but Lean does not accept bare. -/
def mangleField (raw : String) : String :=
  let bare := match raw.toList with
    | [] => false
    | c :: cs => (c.isAlpha || c == '_') && cs.all fun c =>
        c.isAlphanum || c == '_' || c == '\'' || c == '?' || c == '!'
  if bare && raw != "_" && !leanKeywords.contains raw then raw
  else if !raw.isEmpty && !raw.toList.any (fun c => c == '«' || c == '»' || c == '\n' || c == '\r') then
    s!"«{raw}»"
  else
    "airName" ++ String.join (raw.toUTF8.toList.map fun b => s!"_{b.toNat}")

def plainName (name : String) : String :=
  ((name.dropPrefix "«").dropSuffix "»").toString

/-- The spelling of `raw` after `k - 1` taken ones. -/
def suffixed (raw : String) (k : Nat) : String := s!"{raw}_air2lean{k}"

/-- `name` without the suffix of `suffixed`, if it has one. -/
def unsuffixed (name : String) : String :=
  let digits := (name.toList.reverse.takeWhile Char.isDigit).reverse
  let base := (name.dropEnd (String.length (suffixed "" 0) - 1 + digits.length)).toString
  match (String.ofList digits).toNat? with
  | some k => if k != 0 && name == suffixed base k then base else name
  | none => name

/-- `name` (an identifier's text, without `«»`) can be the translator's spelling of the source's `raw`. Two names
of the source can have one spelling (`id` and `id_air2lean1`), so a search by it takes a match only if it is the
one definition that matches and no other name of the program has that spelling. -/
def Spells (raw name : String) : Bool :=
  let base := plainName (mangleField raw)
  name == base || unsuffixed name == base

#guard unsuffixed "id_air2lean12" == "id" && unsuffixed "id_air2lean" == "id_air2lean" &&
  unsuffixed "id_air2lean0" == "id_air2lean0" && unsuffixed "id_air2lean01" == "id_air2lean01" && unsuffixed "x9" == "x9"
#guard Spells "id" "id" && Spells "id" "id_air2lean3" && Spells "id_air2lean3" "id_air2lean3" && Spells "at" "at"
#guard !Spells "id" "ids" && !Spells "id_air2lean3" "id" && !Spells "id" "id_air2lean3_air2lean1"

end Air2Lean
