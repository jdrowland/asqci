import ASQCI

/-!
# Proposition 3 (advantage under noise)

Paper label `prop:pooling-advantage-noise`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Proposition 3 (advantage under noise): global depolarizing channel: there exist p_⋆ and N^⋆. Proof: `Common/ASQCI/Noise/Proposition3Exists.lean`, line 43. -/
alias Proposition_3 := ASQCI.DepolarizingProp.prop3_exists

/-- Proposition 3 (advantage under noise): modified channel ρ ↦ f^p ρ (no upper bound on N), stated in the text after the proposition. Proof: `Common/ASQCI/Noise/Proposition3Exists.lean`, line 69. -/
alias Proposition_3_modified_channel := ASQCI.DepolarizingProp.prop3_modified_exists

end Paper

#check @Paper.Proposition_3
#check @Paper.Proposition_3_modified_channel
#print axioms Paper.Proposition_3
#print axioms Paper.Proposition_3_modified_channel
