import Mathlib
import ASQCI.H2.Trajectory

/-!
# H2 chain: ADAPT selection at finite coupling (Appendix C.2)

Selection with the perturbed gradients `⟨ψ,[H,A_a]ψ⟩`, `H = H⁰ + V`: for `‖V‖ ≤ ε` below an explicit
radius, the first selected molecule is unique and every later selection is a so-far-uncorrected
local pair.
-/

open Finset Real ASQCI.H2Pair

namespace ASQCI
namespace H2Traj

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Type*} {EB EA J : ℝ}

/-- ADAPT selection with the *perturbed* gradients `gt a = ⟨ψ,[H,A_a]ψ⟩` (H = H⁰ + V). -/
def IsSelT (gt : ι ⊕ N → ℝ) (a : ι ⊕ N) : Prop := ∀ b, |gt b| ≤ |gt a|

/-- Gradient perturbation model: the circuit state ψ is exactly a product state `φ`, so
`gt a - gradPool φ a = ⟨ψ,[V,A_a]ψ⟩`, which is bounded by `2ε` (`H2Pert.grad_pert`). -/
def GradClose (EB EA J : ℝ) (φ : ι → ℝ) (ε : ℝ) (gt : ι ⊕ N → ℝ) : Prop :=
  ∀ a, |gt a - gradPool EB EA J φ a| ≤ 2 * ε

/-- First selection at finite coupling: if `4ε < G_s - 2δ`, molecule `r1` is selected uniquely. -/
theorem sel_first_pert (hJ : 0 < J) (hd : 0 < dl EB EA) (_hg : 1 / 200 < thg EB EA J)
    (r1 : ι) {ε : ℝ} (hε : 4 * ε < gradLoc EB EA J r1 (phi0 EB EA J r1) - 2 * dl EB EA)
    {gt : ι ⊕ N → ℝ} (hgt : GradClose EB EA J (phi0 EB EA J r1) ε gt) {a : ι ⊕ N}
    (ha : IsSelT gt a) : a = Sum.inl r1 := by
  have h1 := ha (Sum.inl r1)
  have e1 := hgt (Sum.inl r1)
  simp only [gradPool, Sum.elim_inl] at e1 h1
  have hlow : gradLoc EB EA J r1 (phi0 EB EA J r1) - 2 * ε ≤ |gt (Sum.inl r1)| := by
    have := abs_le.mp e1
    rw [le_abs]; left; linarith [this.1]
  rcases a with r | b
  · by_contra hne
    have hr : r ≠ r1 := fun h => hne (by rw [h])
    have e2 := hgt (Sum.inl r)
    simp only [gradPool, Sum.elim_inl] at e2
    rw [gradLoc_phi0_other r1 hJ hd hr] at e2
    have := abs_le.mp e2
    have hup : |gt (Sum.inl r)| ≤ 2 * dl EB EA + 2 * ε := by
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    linarith
  · have e2 := hgt (Sum.inr b)
    simp only [gradPool, Sum.elim_inr, sub_zero] at e2
    linarith

/-- Later selections at finite coupling: with `3ε < δ`, every unselected-so-far pair has
perturbed gradient `≥ 2δ - 2ε`, while corrected pairs (`|sin 2(φ-θ_g)| ≤ ε/Ω`) and all
non-local generators have `≤ 4ε`; so a still-uncorrected local pair is selected. -/
theorem sel_later_pert (hJ : 0 < J) (hd : 0 < dl EB EA) (r1 : ι) {S : Finset ι} (hS1 : r1 ∈ S)
    (hS : S ≠ Finset.univ) {φ : ι → ℝ} (hR : Rest EB EA J r1 S φ)
    {ε : ℝ} (hε : 3 * ε < dl EB EA)
    (hC : ∀ r ∈ S, |Real.sin (2 * (φ r - thg EB EA J))| ≤ ε / Om EB EA J)
    {gt : ι ⊕ N → ℝ} (hgt : GradClose EB EA J φ ε gt) {a : ι ⊕ N}
    (ha : IsSelT gt a) : ∃ r, r ∉ S ∧ a = Sum.inl r := by
  have hO := Om_pos (EB := EB) (EA := EA) hJ
  obtain ⟨r', hr'⟩ : ∃ r', r' ∉ S := by
    by_contra h; push Not at h; exact hS (Finset.eq_univ_of_forall h)
  have hr1 : r' ≠ r1 := fun h => hr' (h ▸ hS1)
  have hgr' : gradLoc EB EA J r' φ = 2 * dl EB EA := by
    rw [gradLoc_eq hJ hd, hR r' hr']
    have : phi0 EB EA J r1 r' = Real.pi / 4 := by simp [phi0, hr1]
    rw [this]; exact grad_pi4 hJ hd
  have h1 := ha (Sum.inl r')
  have e1 := hgt (Sum.inl r')
  simp only [gradPool, Sum.elim_inl, hgr'] at e1 h1
  have hlow : 2 * dl EB EA - 2 * ε ≤ |gt (Sum.inl r')| := by
    have := abs_le.mp e1
    rw [le_abs]; left; linarith [this.1]
  rcases a with r | b
  · refine ⟨r, ?_, rfl⟩
    intro hrS
    have e2 := hgt (Sum.inl r)
    simp only [gradPool, Sum.elim_inl] at e2
    rw [gradLoc_eq hJ hd] at e2
    have hs := hC r hrS
    have hs' : 2 * Om EB EA J * |Real.sin (2 * (φ r - thg EB EA J))| ≤ 2 * ε := by
      have := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2 * Om EB EA J)
      have h2 : 2 * Om EB EA J * (ε / Om EB EA J) = 2 * ε := by field_simp
      linarith
    have : |gt (Sum.inl r)| ≤ 4 * ε := by
      have hab : |2 * Om EB EA J * Real.sin (2 * (φ r - thg EB EA J))| ≤ 2 * ε := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Om EB EA J)]; exact hs'
      calc |gt (Sum.inl r)| = |(gt (Sum.inl r) - 2 * Om EB EA J * Real.sin (2 * (φ r - thg EB EA J))) + 2 * Om EB EA J * Real.sin (2 * (φ r - thg EB EA J))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * ε + 2 * ε := add_le_add e2 hab
        _ = 4 * ε := by ring
    linarith
  · have e2 := hgt (Sum.inr b)
    simp only [gradPool, Sum.elim_inr, sub_zero] at e2
    linarith

/-- A positive selection radius exists: `ε₀ = min((G_s-2δ)/4, δ/3)/2`-type bound; any
`0 ≤ ε < ε₀` satisfies both hypotheses `hε` of `sel_first_pert` and `sel_later_pert`. -/
theorem sel_radius_exists (hJ : 0 < J) (hd : 0 < dl EB EA) (hg : 1 / 200 < thg EB EA J) (r1 : ι) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, ε < ε₀ →
      4 * ε < gradLoc EB EA J r1 (phi0 EB EA J r1) - 2 * dl EB EA ∧ 3 * ε < dl EB EA := by
  have hG := gradPool_phi0_r1 r1 hJ hd hg
  refine ⟨min ((gradLoc EB EA J r1 (phi0 EB EA J r1) - 2 * dl EB EA) / 4) (dl EB EA / 3),
    lt_min (by linarith) (by linarith), fun ε hε => ⟨?_, ?_⟩⟩
  · have := (lt_min_iff.mp hε).1; linarith
  · have := (lt_min_iff.mp hε).2; linarith

end H2Traj
end ASQCI
