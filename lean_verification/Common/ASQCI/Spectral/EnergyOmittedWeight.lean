import ASQCI.Core.Setting

/-!
# Energy error versus omitted ground-state weight

Lemma 2 of the paper: for nonempty `S ⊆ Z`,
`Δ · Σ_{z∉S} μ_z ≤ E(S) - E0 ≤ W · Σ_{z∉S} μ_z`
(`lemma2_lower`, `lemma2_upper`, `lemma2`).
-/

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace ASQCI
namespace Setting
variable {Z : Type*} [Fintype Z] [DecidableEq Z] (P : Setting Z)

/-- retained ground-state probability -/
private lemma inner_norm_sq_le (S : Finset Z) (v : EuclideanSpace ℂ Z)
    (hv : ∀ z, z ∉ S → v z = 0) :
    ‖inner ℂ P.g v‖ ^ 2 ≤ (∑ z ∈ S, P.mu z) * ‖v‖ ^ 2 := by
  have h1 : inner ℂ P.g v = ∑ z ∈ S, inner ℂ (P.g z) (v z) := by
    rw [PiLp.inner_apply]
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro z _ hz; simp [hv z hz]
  have h2 : ‖inner ℂ P.g v‖ ≤ ∑ z ∈ S, ‖P.g z‖ * ‖v z‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    simpa using norm_inner_le_norm (𝕜 := ℂ) (P.g z) (v z)
  have h3 : (∑ z ∈ S, ‖P.g z‖ * ‖v z‖) ^ 2 ≤ (∑ z ∈ S, ‖P.g z‖ ^ 2) * ∑ z ∈ S, ‖v z‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ z ∈ S, ‖v z‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => by positivity)
  calc ‖inner ℂ P.g v‖ ^ 2 ≤ (∑ z ∈ S, ‖P.g z‖ * ‖v z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ _ := h3
    _ ≤ (∑ z ∈ S, P.mu z) * ‖v‖ ^ 2 := by
        unfold mu
        exact mul_le_mul_of_nonneg_left h4 (Finset.sum_nonneg fun _ _ => by positivity)

/-- **Lemma 2 (lower bound)** -/
theorem lemma2_lower [Nontrivial Z] {S : Finset Z} (hS : S.Nonempty) :
    P.gap * ∑ z ∈ Sᶜ, P.mu z ≤ ES P.H S - P.E0 := by
  have hw : ∑ z ∈ Sᶜ, P.mu z = 1 - ∑ z ∈ S, P.mu z := by
    rw [eq_sub_iff_add_eq, add_comm, Finset.sum_add_sum_compl, P.sum_mu]
  have : P.E0 + P.gap * ∑ z ∈ Sᶜ, P.mu z ≤ ES P.H S := by
    refine P.le_ES hS fun v hv => ?_
    have hn : 0 < ‖v‖ ^ 2 := by have := hv.1; positivity
    unfold rayleigh
    rw [le_div_iff₀ hn]
    have h1 := P.gap_bound v
    have h2 := P.inner_norm_sq_le S v hv.2
    have hg := P.gap_pos
    rw [hw]
    nlinarith [mul_le_mul_of_nonneg_left h2 hg.le]
  linarith

/-- **Lemma 2 (upper bound)** -/
theorem lemma2_upper [Nontrivial Z] {S : Finset Z} (hS : S.Nonempty) :
    ES P.H S - P.E0 ≤ P.width * ∑ z ∈ Sᶜ, P.mu z := by
  have hw : ∑ z ∈ Sᶜ, P.mu z = 1 - ∑ z ∈ S, P.mu z := by
    rw [eq_sub_iff_add_eq, add_comm, Finset.sum_add_sum_compl, P.sum_mu]
  rw [hw]
  by_cases h0 : ∑ z ∈ S, P.mu z = 0
  · obtain ⟨v, hv⟩ := suppSet_nonempty hS
    have := (P.ES_le hv).trans (P.rayleigh_le_Emax hv.1)
    rw [h0]; unfold width; linarith
  · have hpos : 0 < ∑ z ∈ S, P.mu z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun z _ => P.mu_nonneg z) (Ne.symm h0)
    set w := ∑ z ∈ S, P.mu z with hwdef
    let v : EuclideanSpace ℂ Z := WithLp.toLp 2 (fun z => if z ∈ S then P.g z else 0)
    have hvz : ∀ z, v z = if z ∈ S then P.g z else 0 := fun z => rfl
    have hnorm : ‖v‖ ^ 2 = w := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hvz, hwdef, mu]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun z hz => by simp [hz]
      · intro z _ hz; simp [hz]
    have hinner : inner ℂ P.g v = (w : ℂ) := by
      rw [PiLp.inner_apply]
      simp only [hvz, hwdef, mu]
      push_cast
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun z hz => by simp [hz, inner_self_eq_norm_sq_to_K]
      · intro z _ hz; simp [hz]
    have hv : v ∈ suppSet S := by
      refine ⟨?_, fun z hz => by simp [hvz, hz]⟩
      intro h0'
      rw [h0', norm_zero] at hnorm
      nlinarith
    have hr := P.width_bound v
    have hES := P.ES_le hv
    have hn : 0 < ‖v‖ ^ 2 := by rw [hnorm]; exact hpos
    have hip : ‖inner ℂ P.g v‖ ^ 2 = w ^ 2 := by rw [hinner]; simp [abs_of_pos hpos]
    unfold rayleigh at hES
    rw [hnorm] at hr hES
    rw [hip] at hr
    have : qf P.H v / w - P.E0 ≤ P.width * (1 - w) := by
      rw [div_sub' hpos.ne', div_le_iff₀ hpos]
      nlinarith
    linarith

/-- **Lemma 2**: `Δ Σ_{z∉S} μ_z ≤ E(S) - E0 ≤ W Σ_{z∉S} μ_z` for nonempty `S`. -/
theorem lemma2 [Nontrivial Z] {S : Finset Z} (hS : S.Nonempty) :
    P.gap * ∑ z ∈ Sᶜ, P.mu z ≤ ES P.H S - P.E0 ∧
      ES P.H S - P.E0 ≤ P.width * ∑ z ∈ Sᶜ, P.mu z :=
  ⟨P.lemma2_lower hS, P.lemma2_upper hS⟩
end Setting
end ASQCI
