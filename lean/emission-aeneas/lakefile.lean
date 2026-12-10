import Lake
open Lake DSL

package «emission-aeneas» where
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]

require «aeneas» from git "https://github.com/AeneasVerif/aeneas.git" @ "7d2dc3990a5947c7769da8ef5e16c028fc49b592" / "backends/lean"
require CoreLemmas from "../CoreLemmas"
require «monetary-invariants» from "../monetary-invariants"

@[default_target]
lean_lib EmissionAeneas where

@[default_target]
lean_exe axioms where
  root := `Axioms
