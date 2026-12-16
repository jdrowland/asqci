import ASQCI

/-!
# Lemma 2 (energy bounds from omitted probability)

Paper label `lemma:energy-omitted-weight`. See STATEMENT.md (paper and Lean statements side by side)
and ASSUMPTIONS.md (hypotheses and modeling conventions).
The proofs are in `Common/`; this file names them
after the paper and prints their axioms when checked (`lake env lean <this file>`).
-/

namespace Paper

/-- Lemma 2 (energy bounds from omitted probability): both bounds. Proof: `Common/ASQCI/Spectral/EnergyOmittedWeight.lean`, line 105. -/
alias Lemma_2 := ASQCI.Setting.lemma2

end Paper

#check @Paper.Lemma_2
#print axioms Paper.Lemma_2
