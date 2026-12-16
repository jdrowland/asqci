import ASQCI

/-!
# Corollary 2 (ASQD advantage)

Paper label `thm:adapt-sqd-advantage`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Corollary 2 (ASQD advantage): minimum over all single circuits. Proof: `Common/ASQCI/Advantage/Corollary2.lean`, line 78. -/
alias Corollary_2 := ASQCI.Advantage.Corollary2.corollary2_min

end Paper

#check @Paper.Corollary_2
#print axioms Paper.Corollary_2
