import ASQCI.H2C.Mol.Coeff
import ASQCI.H2C.Mol.SecondQuant
import ASQCI.H2C.Proposition2ASQD

/-!
# `‖V_m(d_ℓ)‖ = O(1/d_ℓ)` for the molecular chain

`V_bound`: the chain Hamiltonian `HChain` differs from the sum of isolated-molecule Hamiltonians `H0 (hIso ..)` by an
operator of norm `O(1/d_ℓ)`. This is obtained by combining the coefficient asymptotics `Coeff.coeff_asymptotics` with the
second-quantized perturbation bound `SecondQuant.sqHam_sub_norm_le`; for a degenerate contraction both sides vanish.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Filter ASQCI.Adapt ASQCI.Advantage.Recovery ASQCI.Advantage.Corollary2

namespace ASQCI
namespace H2C
namespace Mol

private lemma sfun_zero_of_not_nondeg {B : SBasis} (hB : ¬ B.NonDeg) (A r : R3) : sfun B A r = 0 := by
  unfold SBasis.NonDeg at hB
  push Not at hB
  have := hB (r - A)
  simpa [sfun] using this

/-- **`‖V_m(d_ℓ)‖ = O(1/d_ℓ)`**: the chain Hamiltonian minus the sum of isolated-molecule Hamiltonians. -/
theorem V_bound (B : SBasis) {ds : ℝ} (hds : 0 < ds) (m : ℕ) (_hm : 1 ≤ m) :
    ∃ C d0 : ℝ, 0 ≤ C ∧ 0 < d0 ∧ ∀ d ≥ d0, ∀ v : EuclideanSpace ℂ (Cfg m),
      ‖Matrix.toEuclideanLin (HChain B ds d m - H0 (hIso B ds)) v‖ ≤ C / d * ‖v‖ := by
  by_cases hB : B.NonDeg
  · obtain ⟨K, d0, hK, hd0, h⟩ := Coeff.coeff_asymptotics hB hds m
    refine ⟨(2 * (Fintype.card (SpIdx m)) ^ 2 + 2 * (Fintype.card (SpIdx m)) ^ 4) * K, d0, by positivity, hd0, ?_⟩
    intro d hd v
    obtain ⟨h1, h2⟩ := h d hd
    have hdpos : 0 < d := lt_of_lt_of_le hd0 hd
    rw [H0_hIso_eq_sqHam]
    refine (SecondQuant.sqHam_sub_norm_le _ _ _ _ v).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have s1 : ∑ p : SpIdx m, ∑ q : SpIdx m, |hChain B ds d m p q - hBlk B ds m p q|
        ≤ ∑ p : SpIdx m, ∑ q : SpIdx m, K / d := 
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h1 p q
    have s2 : ∑ p : SpIdx m, ∑ q : SpIdx m, ∑ r : SpIdx m, ∑ s : SpIdx m,
          |gChain B ds d m p q r s - gBlk B ds m p q r s| ≤
        ∑ p : SpIdx m, ∑ q : SpIdx m, ∑ r : SpIdx m, ∑ s : SpIdx m, K / d :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ =>
        Finset.sum_le_sum fun s _ => h2 p q r s
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s1 s2
    have : (2 * (Fintype.card (SpIdx m) : ℝ) ^ 2 + 2 * (Fintype.card (SpIdx m) : ℝ) ^ 4) * K / d
        = 2 * ((Fintype.card (SpIdx m) : ℝ) * ((Fintype.card (SpIdx m) : ℝ) * (K / d))) +
          2 * ((Fintype.card (SpIdx m) : ℝ) * ((Fintype.card (SpIdx m) : ℝ) *
            ((Fintype.card (SpIdx m) : ℝ) * ((Fintype.card (SpIdx m) : ℝ) * (K / d))))) := by
      ring
    rw [this]
    linarith
  · refine ⟨0, 1, le_rfl, one_pos, ?_⟩
    intro d hd v
    have hz : ∀ (A : R3), (fun r => chi B A r) = fun _ => 0 := by
      intro A; funext r; simp [chi, sfun_zero_of_not_nondeg hB]
    have hfrag : ∀ (d' : ℝ) {m' : ℕ} (i : SpIdx m'), fragMO B ds d' i = fun _ => 0 := by
      intro d' m' i; funext x; simp [fragMO, chi, sfun_zero_of_not_nondeg hB]
    have hlow : ∀ i : SpIdx m, lowdin B ds d i = fun _ => 0 := by
      intro i; funext x; simp [lowdin, hfrag d]
    have hiso : ∀ o : Fin 2, isoMO B ds o = fun _ => 0 := by
      intro o; unfold isoMO; exact hfrag _ _
    have hh : hChain B ds d m = hBlk B ds m := by
      funext i j
      simp [hChain, hBlk, hIsoCoef, oneE, hlow, hiso]
    have hg : gChain B ds d m = gBlk B ds m := by
      funext p q r s
      simp [gChain, gBlk, gIsoCoef, twoE, hlow, hiso]
    have : HChain B ds d m - H0 (hIso B ds) = 0 := by
      rw [H0_hIso_eq_sqHam]; unfold HChain; rw [hh, hg]; simp
    rw [this]; simp
