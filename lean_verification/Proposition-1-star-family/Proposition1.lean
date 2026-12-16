import ASQCI

/-!
# Proposition 1 (advantage for the star Hamiltonian family)

Paper label `prop:star-pooling-advantage`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Proposition 1 (advantage for the star Hamiltonian family): certificate ratio ≤ 1/2 and the expected-energy advantage (Theorem 2 part). Proof: `Common/ASQCI/Star/Prop1.lean`, line 244. -/
alias Proposition_1 := ASQCI.StarProp1.prop1

/-- Proposition 1 (advantage for the star Hamiltonian family): advantage condition and conclusion of Corollary 2 (ASQD part). Proof: `Common/ASQCI/Star/Prop1ASQD.lean`, line 15. -/
alias Proposition_1_corollary2 := ASQCI.StarProp1.prop1_asqd

end Paper

#check @Paper.Proposition_1
#check @Paper.Proposition_1_corollary2
#print axioms Paper.Proposition_1
#print axioms Paper.Proposition_1_corollary2
