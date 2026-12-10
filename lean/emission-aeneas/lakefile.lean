import Lake
open Lake DSL

package «emission-aeneas»

require CoreLemmas from "../CoreLemmas"
require «monetary-invariants» from "../monetary-invariants"

@[default_target]
lean_lib EmissionAeneas

@[default_target]
lean_exe axioms where
  root := `Axioms
