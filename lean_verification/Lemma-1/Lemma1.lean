import ASQCI

/-!
# Lemma 1

Paper label `lemma:adapt-circuit-convergence`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Lemma 1: circuit-energy contraction. Proof: `Common/ASQCI/Adapt/Lemma1.lean`, line 27. -/
alias Lemma_1 := ASQCI.Adapt.Run.lemma1

end Paper

#check @Paper.Lemma_1
#print axioms Paper.Lemma_1
