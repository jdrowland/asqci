import ASQCI

/-!
# Proposition 2 (advantage for weakly coupled H₂ molecules)

Paper label `prop:h2-pooling-advantage`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Proposition 2 (advantage for weakly coupled H₂ molecules): advantage condition and expected-energy advantage over C_0, …, C_m (Theorem 2 part). Proof: `Common/ASQCI/H2C/Mol/Proposition2.lean`, line 136. -/
alias Proposition_2 := ASQCI.H2C.Mol.prop2_sto3g

/-- Proposition 2 (advantage for weakly coupled H₂ molecules): advantage condition and conclusion of Corollary 2 (ASQD part). Proof: `Common/ASQCI/H2C/Mol/Proposition2.lean`, line 158. -/
alias Proposition_2_corollary2 := ASQCI.H2C.Mol.prop2_sto3g_asqd

end Paper

#check @Paper.Proposition_2
#check @Paper.Proposition_2_corollary2
#print axioms Paper.Proposition_2
#print axioms Paper.Proposition_2_corollary2
