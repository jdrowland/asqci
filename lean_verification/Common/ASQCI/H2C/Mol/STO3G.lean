import ASQCI.H2C.Mol.Model

/-!
# The paper's instance: STO-3G hydrogen with `d_s = 1.3 Å`

The STO-3G hydrogen 1s function (Hehre, Stewart, Pople, J. Chem. Phys. 51, 2657 (1969)) as an `SBasis`. The exponents
`α = (3.42525091, 0.62391373, 0.16885540)` include the scale factor ζ = 1.24; the contraction coefficients
`d = (0.15432897, 0.53532814, 0.44463454)` multiply normalized primitives `(2α/π)^{3/4} exp(-α r²)`, so
`c_k = d_k (2α_k/π)^{3/4}` in `SBasis` (the overall normalization is irrelevant since `chi` normalizes). Lengths are in
atomic units (bohr): `d_s = 1.3 Å / 0.529177210903 Å` (CODATA 2018 Bohr radius).
-/

namespace ASQCI
namespace H2C
namespace Mol

/-- STO-3G exponents for hydrogen -/
noncomputable def sto3gAlpha : Fin 3 → ℝ := ![3.42525091, 0.62391373, 0.16885540]
/-- STO-3G contraction coefficients for hydrogen (normalized primitives) -/
noncomputable def sto3gD : Fin 3 → ℝ := ![0.15432897, 0.53532814, 0.44463454]

/-- **The STO-3G hydrogen 1s function** as an `SBasis` -/
noncomputable def sto3gH : SBasis where
  n := 3
  α := sto3gAlpha
  c := fun k => sto3gD k * (2 * sto3gAlpha k / Real.pi) ^ ((3 : ℝ) / 4)
  α_pos := by intro k; fin_cases k <;> norm_num [sto3gAlpha]
  c_ne := ⟨0, by
    have h1 : (0 : ℝ) < 2 * sto3gAlpha 0 / Real.pi := by
      have := Real.pi_pos; norm_num [sto3gAlpha]; positivity
    have h2 := Real.rpow_pos_of_pos h1 ((3 : ℝ) / 4)
    have h3 : sto3gD 0 ≠ 0 := by norm_num [sto3gD]
    exact mul_ne_zero h3 h2.ne'⟩

/-- Bohr radius in Å (CODATA 2018) -/
noncomputable def bohrAngstrom : ℝ := 0.529177210903

/-- the short bond `d_s = 1.3 Å` in bohr -/
noncomputable def dsH2 : ℝ := 1.3 / bohrAngstrom

lemma dsH2_pos : 0 < dsH2 := by norm_num [dsH2, bohrAngstrom]

end Mol
end H2C
end ASQCI
