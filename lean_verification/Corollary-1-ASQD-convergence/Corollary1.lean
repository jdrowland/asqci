import ASQCI

/-!
# Corollary 1 (ASQD convergence)

Paper label `thm:adapt-sqd-convergence`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Corollary 1 (ASQD convergence): the O(e^{-cp} + 1/p) bound for ASQD. Proof: `Common/ASQCI/Convergence/Corollary1Random.lean`, line 43. -/
alias Corollary_1_expectation := ASQCI.Corollary1Random.asqd_bigO_random

/-- Corollary 1 (ASQD convergence): almost-sure convergence for ASQD. Proof: `Common/ASQCI/Convergence/Corollary1Random.lean`, line 77. -/
alias Corollary_1_almost_sure := ASQCI.Corollary1Random.asqd_almost_sure_random

end Paper

#check @Paper.Corollary_1_expectation
#check @Paper.Corollary_1_almost_sure
#print axioms Paper.Corollary_1_expectation
#print axioms Paper.Corollary_1_almost_sure
