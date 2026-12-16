import ASQCI

/-!
# Theorem 1 (ASQCI convergence)

Paper label `thm:adapt-qsci-convergence`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Theorem 1 (ASQCI convergence): the O(e^{-cp} + 1/p) bound. Proof: `Common/ASQCI/Convergence/Theorem1.lean`, line 300. -/
alias Theorem_1_expectation := ASQCI.Theorem1.theorem1_bigO

/-- Theorem 1 (ASQCI convergence): the explicit bound displayed after Theorem 1 in the paper: E[E_p - E_0] <= 4WL/(e N F_min p) + 4W(E_init - E_0) e^{-cp}/Delta for p >= 1, L = |supp g|. Proof: `Common/ASQCI/Convergence/Theorem1.lean`, line 100. -/
alias Theorem_1_explicit_bound := ASQCI.Theorem1.expected_error_bound

/-- Theorem 1 (ASQCI convergence): E_p -> E_0 almost surely. Proof: `Common/ASQCI/Convergence/Theorem1AlmostSure.lean`, line 141. -/
alias Theorem_1_almost_sure := ASQCI.Theorem1Ae.almost_sure_convergence

end Paper

#check @Paper.Theorem_1_expectation
#check @Paper.Theorem_1_explicit_bound
#check @Paper.Theorem_1_almost_sure
#print axioms Paper.Theorem_1_expectation
#print axioms Paper.Theorem_1_explicit_bound
#print axioms Paper.Theorem_1_almost_sure
