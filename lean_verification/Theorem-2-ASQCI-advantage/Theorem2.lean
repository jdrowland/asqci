import ASQCI

/-!
# Theorem 2 (ASQCI advantage)

Paper label `thm:adapt-qsci-advantage`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Theorem 2 (ASQCI advantage): minimum over all single circuits. Proof: `Common/ASQCI/Advantage/Theorem2.lean`, line 100. -/
alias Theorem_2 := ASQCI.Advantage.theorem2_min

/-- Theorem 2 (ASQCI advantage): one single circuit j. Proof: `Common/ASQCI/Advantage/Theorem2.lean`, line 86. -/
alias Theorem_2_per_circuit := ASQCI.Advantage.theorem2

end Paper

#check @Paper.Theorem_2
#check @Paper.Theorem_2_per_circuit
#print axioms Paper.Theorem_2
#print axioms Paper.Theorem_2_per_circuit
