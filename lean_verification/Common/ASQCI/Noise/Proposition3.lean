import Mathlib
import ASQCI.Core.Bridge
import ASQCI.Spectral.EnergyOmittedWeight
import ASQCI.Sampling.Shots
import ASQCI.Advantage.Theorem2
import ASQCI.Noise.DepolarizingIneq
import ASQCI.Adapt.Lemma1

/-!
# Proposition 3: advantage under global depolarizing noise

For circuits `C_1,…,C_p` run under a global depolarizing channel (`q_j(z) = f^j |⟨z|ψ_j⟩|² +
(1-f^j) 2^{-n}`) or its trace-decreasing modification (`q_j(z) = f^j |⟨z|ψ_j⟩|²`), pooled ASQCI has
strictly lower expected energy than single-circuit QSCI with the same total number of shots, once
`p⋆` is such that `E_{p⋆}^circ - E0 < Δ²(1-w0)/(8W)`, `N ≥ N⋆`, and `p ≥ max{p⋆, p₁}`.

The generic argument is `core`; `prop3_depolarizing` and `prop3_modified` instantiate it for the two
channels, and `prop3_depolarizing_run` / `prop3_modified_run` specialize to a run of Algorithm 2.
The constants `T⋆`, `β⋆`, `N⋆`, `p₁` of the paper are `Tstar`, `betaStar`, `Nstar`, `p1`.
The existence of a suitable `p⋆` along an ADAPT trajectory is `DepolarizingProp.prop3_exists` and `DepolarizingProp.prop3_modified_exists` (Noise/Proposition3Exists.lean).
-/

open Finset
open scoped InnerProductSpace ComplexOrder
namespace ASQCI
namespace DepolarizingProp
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Product of the one-shot miss bounds `1 - q_j ≤ d e^{-f^j a_j + f^j e}` over `j ∈ [1,p]`, `N` shots each. -/
lemma prod_pow_bound {p N : ℕ} (d e f : ℝ) (a : ℕ → ℝ) (qq : ↥(Finset.Icc 1 p) → ℝ)
    (_hd : 0 ≤ d)
    (hq0 : ∀ j, 0 ≤ 1 - qq j)
    (hq : ∀ j : ↥(Finset.Icc 1 p), 1 - qq j ≤ d * Real.exp (-(f ^ (j : ℕ) * a j) + f ^ (j : ℕ) * e)) :
    ∏ j, (1 - qq j) ^ N ≤ d ^ (p * N) *
      Real.exp (N * (e * ∑ j ∈ Finset.Icc 1 p, f ^ j) - N * ∑ j ∈ Finset.Icc 1 p, f ^ j * a j) := by
  have h1 : ∏ j, (1 - qq j) ^ N ≤ ∏ j : ↥(Finset.Icc 1 p), (d * Real.exp (-(f ^ (j : ℕ) * a j) + f ^ (j : ℕ) * e)) ^ N :=
    Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hq0 j) N)
      (fun j _ => pow_le_pow_left₀ (hq0 j) (hq j) N)
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
  simp only [Finset.card_univ, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
  rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_coe_sort (Finset.Icc 1 p) (fun j => f ^ j * a j),
    Finset.sum_coe_sort (Finset.Icc 1 p) (fun j => f ^ j * e)]
  rw [← Finset.sum_mul, mul_comm e]
  ring


/-- Generic core of Proposition 3 (both channels). -/
theorem core (P : Setting Z) [Nontrivial Z] {p : ℕ} (hp : 1 ≤ p)
    (M : Shots.ShotModel Z ↥(Finset.Icc 1 p)) {S0 T : Finset Z} (hS0 : S0.Nonempty)
    (hST : S0 ⊆ T)
    (hw0 : ∑ z ∈ S0, P.mu z < 1)
    (hT : ES P.H T - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width))
    (N : ℕ) (K d β f : ℝ) (s : Z → ℝ)
    (hK2 : K ≤ 2) (hd : 0 < d)
    (hβ : Real.log (8 * P.width / P.gap) ≤ N * β)
    (hs0 : ∀ z, 0 ≤ s z) (hsβ : ∀ z ∈ T \ S0, β ≤ s z)
    (hprod : ∀ z ∈ S0ᶜ, ∏ j, (1 - Shots.q M j z) ^ N ≤ K * d ^ (p * N) * Real.exp (-(N * s z)))
    (hsingle : ∀ z, d ^ (p * N) * (1 - ((p * N : ℕ) : ℝ) * f ^ p) ≤
      (1 - Shots.q M ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩⟩ z) ^ (p * N))
    (hf : (p : ℝ) * N * f ^ p < 1 / 2) :
    Shots.expect M (fun _ => N) (fun ω => ES P.H (Shots.retained S0 ω))
      < Shots.expect (M.single ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩⟩) (fun _ : Unit => p * N)
          (fun ω => ES P.H (Shots.retained S0 ω)) := by
  have hΔ := P.gap_pos
  have hW := P.width_pos
  set ω := 1 - ∑ z ∈ S0, P.mu z with hω
  have hω0 : 0 < ω := by rw [hω]; linarith
  have hsumc : ∑ z ∈ S0ᶜ, P.mu z = ω := by
    rw [hω, eq_sub_iff_add_eq, add_comm, Finset.sum_add_sum_compl, P.sum_mu]
  set c := P.gap / (8 * P.width) with hc
  have hc0 : 0 < c := by positivity
  set A := d ^ (p * N) with hA
  have hA0 : 0 < A := pow_pos hd _
  -- exp(-Nβ) ≤ c
  have hx : 0 < 8 * P.width / P.gap := div_pos (by linarith) hΔ
  have hexp : Real.exp (-((N : ℝ) * β)) ≤ c := by
    have e : Real.exp (-Real.log (8 * P.width / P.gap)) = c := by
      rw [Real.exp_neg, Real.exp_log hx, inv_div]
    calc Real.exp (-((N : ℝ) * β)) ≤ Real.exp (-Real.log (8 * P.width / P.gap)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = c := e
  -- tail
  have hTne : T.Nonempty := hS0.mono hST
  have htail : ∑ z ∈ Tᶜ, P.mu z < c * ω := by
    have h1 := P.lemma2_lower hTne
    have h2 : P.gap * ∑ z ∈ Tᶜ, P.mu z < P.gap * (c * ω) := by
      have : P.gap * (c * ω) = P.gap ^ 2 * ω / (8 * P.width) := by rw [hc]; field_simp
      rw [this]; linarith
    exact lt_of_mul_lt_mul_left h2 hΔ.le
  -- pointwise bound on mu z * exp(-N s z)
  have hpt : ∀ z ∈ S0ᶜ, P.mu z * Real.exp (-((N : ℝ) * s z))
      ≤ P.mu z * c + (if z ∈ T then 0 else P.mu z) := by
    intro z hz
    have hmu := P.mu_nonneg z
    by_cases hzT : z ∈ T
    · have hz' : z ∈ T \ S0 := Finset.mem_sdiff.mpr ⟨hzT, by simpa using hz⟩
      have : Real.exp (-((N : ℝ) * s z)) ≤ c := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hexp
        have := hsβ z hz'
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      simp only [hzT, ite_true, add_zero]
      exact mul_le_mul_of_nonneg_left this hmu
    · have : Real.exp (-((N : ℝ) * s z)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := hs0 z
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      simp only [hzT, ite_false]
      nlinarith
  have hsumexp : ∑ z ∈ S0ᶜ, P.mu z * Real.exp (-((N : ℝ) * s z)) < 2 * (c * ω) := by
    refine lt_of_le_of_lt (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumc]
    have h3 : ∑ z ∈ S0ᶜ, (if z ∈ T then (0:ℝ) else P.mu z) ≤ ∑ z ∈ Tᶜ, P.mu z := by
      calc ∑ z ∈ S0ᶜ, (if z ∈ T then (0:ℝ) else P.mu z)
          ≤ ∑ z, (if z ∈ T then (0:ℝ) else P.mu z) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun z _ _ => by by_cases h : z ∈ T <;> simp [h, P.mu_nonneg])
        _ = ∑ z ∈ Tᶜ, P.mu z := Advantage.omittedOf_eq_compl P.mu T
    nlinarith
  have hsumexp0 : 0 ≤ ∑ z ∈ S0ᶜ, P.mu z * Real.exp (-((N : ℝ) * s z)) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (P.mu_nonneg z) (Real.exp_pos _).le
  have hM : Shots.Mpool M (fun _ => N) S0 P.mu ≤ K * A * ∑ z ∈ S0ᶜ, P.mu z * Real.exp (-((N : ℝ) * s z)) := by
    unfold Shots.Mpool
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have := mul_le_mul_of_nonneg_left (hprod z hz) (P.mu_nonneg z)
    refine this.trans (le_of_eq ?_)
    ring
  have hM2 : P.width * Shots.Mpool M (fun _ => N) S0 P.mu < P.gap * ω / 2 * A := by
    have h1 : K * A * ∑ z ∈ S0ᶜ, P.mu z * Real.exp (-((N : ℝ) * s z))
        ≤ 2 * A * ∑ z ∈ S0ᶜ, P.mu z * Real.exp (-((N : ℝ) * s z)) := by
      have : K * A ≤ 2 * A := mul_le_mul_of_nonneg_right hK2 hA0.le
      exact mul_le_mul_of_nonneg_right this hsumexp0
    have h2 : 2 * A * ∑ z ∈ S0ᶜ, P.mu z * Real.exp (-((N : ℝ) * s z)) < 2 * A * (2 * (c * ω)) :=
      mul_lt_mul_of_pos_left hsumexp (by positivity)
    have h3 : P.width * (2 * A * (2 * (c * ω))) = P.gap * ω / 2 * A := by
      rw [hc]; field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left (hM.trans h1) hW.le
    have h5 := mul_lt_mul_of_pos_left h2 hW
    linarith
  -- single lower bound
  have hS : A * ω / 2 ≤ ∑ z ∈ S0ᶜ, P.mu z * (1 - Shots.q M ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩⟩ z) ^ (p * N) := by
    have hfac : A / 2 ≤ A * (1 - ((p * N : ℕ) : ℝ) * f ^ p) := by
      push_cast; nlinarith
    calc A * ω / 2 = ∑ z ∈ S0ᶜ, P.mu z * (A / 2) := by rw [← Finset.sum_mul, hsumc]; ring
      _ ≤ _ := Finset.sum_le_sum fun z _ => by
        refine mul_le_mul_of_nonneg_left ((hfac.trans (hsingle z))) (P.mu_nonneg z)
  have hcard : ∑ _i : ↥(Finset.Icc 1 p), N = p * N := by
    simp [Finset.sum_const, Nat.card_Icc]
  have h1 := Advantage.pooled_energy_le P M (fun _ => N) hS0
  have h2 := Advantage.single_energy_ge P M ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩⟩ (p * N) hS0
  have h3 := mul_le_mul_of_nonneg_left hS hΔ.le
  linarith


/-! ### Definitions of the paper's constants -/

/-- `T_⋆ = S_0 ∪ {z : ⟨z|ψ_{p⋆}⟩ ≠ 0}` -/
noncomputable def Tstar (S0 : Finset Z) (ψ : EuclideanSpace ℂ Z) : Finset Z :=
  S0 ∪ Finset.univ.filter (fun z => ψ z ≠ 0)

/-- `β_⋆ = f^{p⋆} min_{z ∈ T_⋆ \ S_0} |⟨z|ψ_{p⋆}⟩|²` (`ψ = |ψ_{p⋆}⟩`); the `0` branch is junk,
excluded by `Tstar_sdiff_nonempty`. -/
noncomputable def betaStar (f : ℝ) (pstar : ℕ) (S0 : Finset Z) (ψ : EuclideanSpace ℂ Z) : ℝ :=
  if h : (Tstar S0 ψ \ S0).Nonempty then
    f ^ pstar * (Tstar S0 ψ \ S0).inf' h (fun z => ‖ψ z‖ ^ 2) else 0

/-- `N⋆ = ⌈ β_⋆⁻¹ ln(8W/Δ) ⌉` -/
noncomputable def Nstar (P : Setting Z) [Nontrivial Z] (β : ℝ) : ℕ :=
  ⌈1 / β * Real.log (8 * P.width / P.gap)⌉₊

/-- `p₁ = ⌈ 2/(1-f) ln(4N/(1-f)) ⌉` -/
noncomputable def p1 (f : ℝ) (N : ℕ) : ℕ := ⌈2 / (1 - f) * Real.log (4 * N / (1 - f))⌉₊

omit [DecidableEq Z] in
/-- A coordinate's squared modulus is at most the squared norm. -/
lemma sq_norm_apply_le (ψ : EuclideanSpace ℂ Z) (z : Z) : ‖ψ z‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (f := fun z => ‖ψ z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)

/-- The energy of the span `T⋆` is at most the energy of `ψ`. -/
lemma qf_mem_Tstar (P : Setting Z) [Nontrivial Z] (S0 : Finset Z) {ψ : EuclideanSpace ℂ Z}
    (hψ : ‖ψ‖ = 1) : ES P.H (Tstar S0 ψ) ≤ qf P.H ψ := by
  have hm : ψ ∈ suppSet (Tstar S0 ψ) := by
    refine ⟨?_, fun z hz => ?_⟩
    · intro h; rw [h] at hψ; simp at hψ
    · by_contra hne
      exact hz (Finset.mem_union_right _ (by simpa using hne))
  have := P.ES_le hm
  unfold rayleigh at this
  rwa [hψ, one_pow, div_one] at this

/-- `T_⋆ \ S_0` is nonempty: `|ψ_{p⋆}⟩` cannot be supported on `S_0`. -/
lemma Tstar_sdiff_nonempty (P : Setting Z) [Nontrivial Z] {S0 : Finset Z} (hS0 : S0.Nonempty)
    (hw0 : ∑ z ∈ S0, P.mu z < 1) {ψ : EuclideanSpace ℂ Z} (hψ : ‖ψ‖ = 1)
    (hE : qf P.H ψ - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width)) :
    (Tstar S0 ψ \ S0).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
  have hm : ψ ∈ suppSet S0 := by
    refine ⟨?_, fun z hz => ?_⟩
    · intro h; rw [h] at hψ; simp at hψ
    · by_contra hn
      exact hz (hne (Finset.mem_union_right _ (by simpa using hn)))
  have h1 := P.ES_le hm
  unfold rayleigh at h1
  rw [hψ, one_pow, div_one] at h1
  have h2 := P.lemma2_lower hS0
  have hsum : ∑ z ∈ S0ᶜ, P.mu z = 1 - ∑ z ∈ S0, P.mu z := by
    rw [eq_sub_iff_add_eq, add_comm, Finset.sum_add_sum_compl, P.sum_mu]
  rw [hsum] at h2
  have hΔ := P.gap_pos; have hW := P.width_pos
  have hgW := P.gap_le_width
  set ω := 1 - ∑ z ∈ S0, P.mu z
  have hω : 0 < ω := by simp only [ω]; linarith
  have h3 : P.gap ^ 2 * ω / (8 * P.width) ≤ P.gap * ω / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hΔ hω]
  nlinarith [mul_pos hΔ hω]

/-- `β⋆ > 0`. -/
lemma betaStar_pos (P : Setting Z) [Nontrivial Z] {S0 : Finset Z} (hS0 : S0.Nonempty)
    (hw0 : ∑ z ∈ S0, P.mu z < 1) {f : ℝ} (hf : 0 < f) (pstar : ℕ) {ψ : EuclideanSpace ℂ Z}
    (hψ : ‖ψ‖ = 1)
    (hE : qf P.H ψ - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width)) :
    0 < betaStar f pstar S0 ψ := by
  have hne := Tstar_sdiff_nonempty P hS0 hw0 hψ hE
  unfold betaStar
  rw [dite_eq_left hne]
  refine mul_pos (pow_pos hf _) ?_
  rw [Finset.lt_inf'_iff]
  intro z hz
  rw [Finset.mem_sdiff] at hz
  have : ψ z ≠ 0 := by
    have := hz.1
    unfold Tstar at this
    rw [Finset.mem_union] at this
    rcases this with h | h
    · exact absurd h hz.2
    · simpa using h
  positivity

/-- `β⋆` lower-bounds `f^{p⋆} |⟨z|ψ_{p⋆}⟩|²` on `T⋆ \ S0`. -/
lemma betaStar_le (P : Setting Z) [Nontrivial Z] {S0 : Finset Z} (hS0 : S0.Nonempty)
    (hw0 : ∑ z ∈ S0, P.mu z < 1) {f : ℝ} (hf : 0 < f) (pstar : ℕ) {ψ : EuclideanSpace ℂ Z}
    (hψ : ‖ψ‖ = 1)
    (hE : qf P.H ψ - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width))
    {z : Z} (hz : z ∈ Tstar S0 ψ \ S0) :
    betaStar f pstar S0 ψ ≤ f ^ pstar * ‖ψ z‖ ^ 2 := by
  have hne := Tstar_sdiff_nonempty P hS0 hw0 hψ hE
  unfold betaStar
  rw [dite_eq_left hne]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hz) (pow_pos hf _).le

/-- `N⋆ ≥ 1`. -/
lemma Nstar_pos (P : Setting Z) [Nontrivial Z] {β : ℝ} (hβ : 0 < β) : 1 ≤ Nstar P β := by
  unfold Nstar
  have hx : 1 < 8 * P.width / P.gap := by
    rw [lt_div_iff₀ P.gap_pos]; nlinarith [P.gap_le_width, P.gap_pos]
  have : 0 < Real.log (8 * P.width / P.gap) := Real.log_pos hx
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'

/-- `N ≥ N⋆` gives `ln(8W/Δ) ≤ N β`. -/
lemma log_le_Nbeta (P : Setting Z) [Nontrivial Z] {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : Nstar P β ≤ N) : Real.log (8 * P.width / P.gap) ≤ N * β := by
  have h1 : 1 / β * Real.log (8 * P.width / P.gap) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have := mul_le_mul_of_nonneg_right h1 hβ.le
  have e : 1 / β * Real.log (8 * P.width / P.gap) * β = Real.log (8 * P.width / P.gap) := by
    field_simp
  linarith


/-! ### Proposition 3 -/

section main
variable (P : Setting Z) [Nontrivial Z]

/-- **Proposition 3 (global depolarizing channel).**  Circuits `C_1,…,C_p` (index `j ∈ [1,p]`),
`N` shots each, sampling probabilities `q_j(z) = f^j |⟨z|ψ_j⟩|² + (1-f^j) 2^{-n}`
(`hq`; `ψ j` is the state of `C_j`, unit vectors); `p⋆ ∈ [1,p]` with
`E_{p⋆}^circ - E0 < Δ²(1-w0)/(8W)` (`hE`, `E_j^circ = qf H (ψ j)`); `S0` nonempty with `w0 < 1`;
`N⋆ ≤ N ≤ (1-f)(2^n-1) ln 2 / f`; `p ≥ max{p⋆, p₁}`.  Then
`E[E_p^ASQCI] < E[E_p^{single,QSCI}]` (QSCI: all `p N` shots from `C_p`). -/
theorem prop3_depolarizing {p : ℕ} (M : Shots.ShotModel Z ↥(Finset.Icc 1 p))
    {S0 : Finset Z} (hS0 : S0.Nonempty) (hw0 : ∑ z ∈ S0, P.mu z < 1)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) {n : ℕ} (hn : 1 ≤ n)
    (ψ : ℕ → EuclideanSpace ℂ Z) (hψ : ∀ j, 1 ≤ j → j ≤ p → ‖ψ j‖ = 1)
    (hq : ∀ (j : ↥(Finset.Icc 1 p)) z, Shots.q M j z
      = f ^ (j : ℕ) * ‖ψ j z‖ ^ 2 + (1 - f ^ (j : ℕ)) * (1 / (2 : ℝ) ^ n))
    {pstar : ℕ} (hps1 : 1 ≤ pstar) (hpsp : pstar ≤ p)
    (hE : qf P.H (ψ pstar) - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width))
    {N : ℕ} (hN1 : Nstar P (betaStar f pstar S0 (ψ pstar)) ≤ N)
    (hN2 : (N : ℝ) ≤ (1 - f) * ((2 : ℝ) ^ n - 1) * Real.log 2 / f)
    (hp1 : p1 f N ≤ p) :
    Shots.expect M (fun _ => N) (fun ω => ES P.H (Shots.retained S0 ω))
      < Shots.expect (M.single ⟨p, Finset.mem_Icc.mpr ⟨le_trans hps1 hpsp, le_rfl⟩⟩)
          (fun _ : Unit => p * N) (fun ω => ES P.H (Shots.retained S0 ω)) := by
  have hp : 1 ≤ p := le_trans hps1 hpsp
  have hψs := hψ pstar hps1 hpsp
  have hβ := betaStar_pos P hS0 hw0 hf0 pstar hψs hE
  have hN1' : 1 ≤ N := (Nstar_pos P hβ).trans hN1
  set D : ℝ := (2 : ℝ) ^ n with hD
  have hD1 : 1 < D := one_lt_pow₀ (by norm_num) (by omega)
  set d : ℝ := 1 - 1 / D with hd
  have hd0 : 0 < d := by
    rw [hd]; have : 1 / D < 1 := by rw [div_lt_one (by linarith)]; exact hD1
    linarith
  have ha1 : ∀ (j : ↥(Finset.Icc 1 p)) z, ‖ψ j z‖ ^ 2 ≤ 1 := by
    intro j z
    have hj := Finset.mem_Icc.mp j.2
    have := sq_norm_apply_le (ψ j) z
    rwa [hψ j hj.1 hj.2, one_pow] at this
  have hq0 : ∀ (j : ↥(Finset.Icc 1 p)) z, 0 ≤ 1 - Shots.q M j z := by
    intro j z
    rw [hq j z]
    have h0 : 0 ≤ f ^ (j : ℕ) := (pow_pos hf0 _).le
    have h1 : f ^ (j : ℕ) ≤ 1 := pow_le_one₀ hf0.le hf1.le
    have h2 : 0 ≤ 1 / D := by positivity
    have := ha1 j z
    have := sq_nonneg ‖ψ j z‖
    nlinarith [mul_nonneg h0 (sub_nonneg.2 (ha1 j z)), mul_nonneg (sub_nonneg.2 h1) h2]
  refine core P hp M hS0 (T := Tstar S0 (ψ pstar)) Finset.subset_union_left hw0
    (lt_of_le_of_lt (sub_le_sub_right (qf_mem_Tstar P S0 hψs) _) hE)
    N 2 d (betaStar f pstar S0 (ψ pstar)) f
    (fun z => ∑ j ∈ Finset.Icc 1 p, f ^ j * ‖ψ j z‖ ^ 2) le_rfl hd0
    (log_le_Nbeta P hβ hN1) (fun z => Finset.sum_nonneg fun j hj =>
      mul_nonneg (pow_pos hf0 _).le (sq_nonneg _)) ?_ ?_ ?_ ?_
  · intro z hz
    have hpstar : pstar ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hps1, hpsp⟩
    refine le_trans (betaStar_le P hS0 hw0 hf0 pstar hψs hE hz) ?_
    exact Finset.single_le_sum (f := fun j => f ^ j * ‖ψ j z‖ ^ 2)
      (fun j _ => mul_nonneg (pow_pos hf0 _).le (sq_nonneg _)) hpstar
  · intro z _
    have hb := prod_pow_bound (p := p) (N := N) d (1 / (D - 1)) f (fun j => ‖ψ j z‖ ^ 2)
      (fun j => Shots.q M j z) hd0.le (fun j => hq0 j z) (fun j => by
        have := DepolarizingIneq.miss_le_exp D (f ^ (j : ℕ)) (‖ψ j z‖ ^ 2) hD1
          (pow_pos hf0 _).le (sq_nonneg _)
        rw [hq j z, hd]
        simpa only [mul_one_div] using this)
    refine hb.trans ?_
    have h2 := DepolarizingIneq.exp_factor_le_two D f N p hD1 hf0 hf1 (Nat.cast_nonneg N) hN2
    have e : (N : ℝ) * (1 / (D - 1) * ∑ j ∈ Finset.Icc 1 p, f ^ j)
        = N / (D - 1) * ∑ j ∈ Finset.Icc 1 p, f ^ j := by ring
    rw [e, sub_eq_add_neg, Real.exp_add]
    have hA0 : 0 < d ^ (p * N) := pow_pos hd0 _
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-((N : ℝ) * ∑ j ∈ Finset.Icc 1 p, f ^ j * ‖ψ j z‖ ^ 2))).le
    nlinarith
  · intro z
    have := DepolarizingIneq.single_pow_lower D f (‖ψ p z‖ ^ 2) (p * N) p hD1 hf0.le hf1.le (ha1 ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩⟩ z)
    rw [hq _ z]
    exact this
  · exact DepolarizingIneq.pNfp_lt_half f N p hf0 hf1 (by exact_mod_cast hN1') hp1


/-- **Proposition 3, modified (trace-decreasing) channel `ρ ↦ f^p ρ`**: `q_j(z) = f^j |⟨z|ψ_j⟩|²`.
Same conclusion for every `N ≥ N⋆` (no upper bound) and `p ≥ max{p⋆, p₁}`. -/
theorem prop3_modified {p : ℕ} (M : Shots.ShotModel Z ↥(Finset.Icc 1 p))
    {S0 : Finset Z} (hS0 : S0.Nonempty) (hw0 : ∑ z ∈ S0, P.mu z < 1)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (ψ : ℕ → EuclideanSpace ℂ Z) (hψ : ∀ j, 1 ≤ j → j ≤ p → ‖ψ j‖ = 1)
    (hq : ∀ (j : ↥(Finset.Icc 1 p)) z, Shots.q M j z = f ^ (j : ℕ) * ‖ψ j z‖ ^ 2)
    {pstar : ℕ} (hps1 : 1 ≤ pstar) (hpsp : pstar ≤ p)
    (hE : qf P.H (ψ pstar) - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width))
    {N : ℕ} (hN1 : Nstar P (betaStar f pstar S0 (ψ pstar)) ≤ N)
    (hp1 : p1 f N ≤ p) :
    Shots.expect M (fun _ => N) (fun ω => ES P.H (Shots.retained S0 ω))
      < Shots.expect (M.single ⟨p, Finset.mem_Icc.mpr ⟨le_trans hps1 hpsp, le_rfl⟩⟩)
          (fun _ : Unit => p * N) (fun ω => ES P.H (Shots.retained S0 ω)) := by
  have hp : 1 ≤ p := le_trans hps1 hpsp
  have hψs := hψ pstar hps1 hpsp
  have hβ := betaStar_pos P hS0 hw0 hf0 pstar hψs hE
  have hN1' : 1 ≤ N := (Nstar_pos P hβ).trans hN1
  have ha1 : ∀ (j : ↥(Finset.Icc 1 p)) z, ‖ψ j z‖ ^ 2 ≤ 1 := by
    intro j z
    have hj := Finset.mem_Icc.mp j.2
    have := sq_norm_apply_le (ψ j) z
    rwa [hψ j hj.1 hj.2, one_pow] at this
  have hq0 : ∀ (j : ↥(Finset.Icc 1 p)) z, 0 ≤ 1 - Shots.q M j z := by
    intro j z
    rw [hq j z]
    have h0 : 0 ≤ f ^ (j : ℕ) := (pow_pos hf0 _).le
    have h1 : f ^ (j : ℕ) ≤ 1 := pow_le_one₀ hf0.le hf1.le
    nlinarith [mul_nonneg h0 (sub_nonneg.2 (ha1 j z))]
  refine core P hp M hS0 (T := Tstar S0 (ψ pstar)) Finset.subset_union_left hw0
    (lt_of_le_of_lt (sub_le_sub_right (qf_mem_Tstar P S0 hψs) _) hE)
    N 1 1 (betaStar f pstar S0 (ψ pstar)) f
    (fun z => ∑ j ∈ Finset.Icc 1 p, f ^ j * ‖ψ j z‖ ^ 2) (by norm_num) one_pos
    (log_le_Nbeta P hβ hN1) (fun z => Finset.sum_nonneg fun j hj =>
      mul_nonneg (pow_pos hf0 _).le (sq_nonneg _)) ?_ ?_ ?_ ?_
  · intro z hz
    have hpstar : pstar ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hps1, hpsp⟩
    refine le_trans (betaStar_le P hS0 hw0 hf0 pstar hψs hE hz) ?_
    exact Finset.single_le_sum (f := fun j => f ^ j * ‖ψ j z‖ ^ 2)
      (fun j _ => mul_nonneg (pow_pos hf0 _).le (sq_nonneg _)) hpstar
  · intro z _
    have hb := prod_pow_bound (p := p) (N := N) 1 0 f (fun j => ‖ψ j z‖ ^ 2)
      (fun j => Shots.q M j z) zero_le_one (fun j => hq0 j z) (fun j => by
        rw [hq j z]
        have := Real.add_one_le_exp (-(f ^ (j : ℕ) * ‖ψ j z‖ ^ 2))
        simp only [mul_zero, add_zero, one_mul]
        linarith)
    simpa using hb
  · intro z
    have hj : (⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩⟩ : ↥(Finset.Icc 1 p)).1 = p := rfl
    rw [hq _ z, one_pow, one_mul]
    set a := ‖ψ p z‖ ^ 2
    have hfp1 : f ^ p ≤ 1 := pow_le_one₀ hf0.le hf1.le
    have ha : a ≤ 1 := ha1 ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩⟩ z
    have hB : 1 - ((p * N : ℕ) : ℝ) * f ^ p ≤ (1 - f ^ p) ^ (p * N) := by
      have := one_add_mul_le_pow (a := -f ^ p) (by linarith) (p * N)
      simpa [sub_eq_add_neg, mul_comm] using this
    refine hB.trans ?_
    simp only []
    refine pow_le_pow_left₀ (by linarith) ?_ _
    have : 0 ≤ f ^ p := (pow_pos hf0 p).le
    nlinarith
  · exact DepolarizingIneq.pNfp_lt_half f N p hf0 hf1 (by exact_mod_cast hN1') hp1


/-! ### Existence of `p⋆` (via Lemma 1) and the Run-level statements -/

open Adapt in
/-- Existence of `p⋆`: along an ADAPT run satisfying the pool condition with `E_0^circ < E_1`,
for every `θ > 0` there is `J ≥ 1` (depending only on `E_0^circ - E0`, `γ`, `θ`) such that every
run of length `p ≥ J` with the same initial energy has `E_j^circ - E0 < θ` for all `J ≤ j ≤ p`.
(Take `θ = Δ²(1-w0)/(8W)` for (eqn:depolarizing-pstar-condition); any such `j` is a valid `p⋆`.) -/
theorem exists_pstar {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p0 : ℕ}
    (R0 : Run P pool Λ ψ0 p0) {κ : ℝ} (hκ : R0.PoolCondition κ)
    (hlt : Ecirc P ψ0 (R0.C 0) < P.E1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ (p : ℕ) (R : Run P pool Λ ψ0 p), R.PoolCondition κ →
      Ecirc P ψ0 (R.C 0) = Ecirc P ψ0 (R0.C 0) → J ≤ p →
      ∀ j, J ≤ j → j ≤ p → Ecirc P ψ0 (R.C j) - P.E0 < θ := by
  obtain ⟨⟨hγ0, hγ1⟩, -⟩ := R0.lemma1 hκ hlt
  set γ := 1 - κ * (P.E1 - Ecirc P ψ0 (R0.C 0)) / Λ with hγ
  set Ei := Ecirc P ψ0 (R0.C 0) with hEi
  have hpos : 0 < θ / (Ei - P.E0 + 1) := by
    have : P.E0 ≤ Ei := R0.E0_le_energy (Nat.zero_le _)
    have : 0 < Ei - P.E0 + 1 := by linarith
    positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).eventually (gt_mem_nhds hpos)
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max 1 J0, le_max_left _ _, fun p R hR hE0 hJp j hj hjp => ?_⟩
  have hlt' : Ecirc P ψ0 (R.C 0) < P.E1 := by rw [hE0]; exact hlt
  obtain ⟨⟨hγ0', hγ1'⟩, hbd⟩ := R.lemma1 hR hlt'
  have hb := (hbd j hjp).2
  rw [hE0, ← hγ] at hb
  have hE0le : P.E0 ≤ Ei := R0.E0_le_energy (Nat.zero_le _)
  have hγj : γ ^ j < θ / (Ei - P.E0 + 1) := hJ0 j ((le_max_right _ _).trans hj)
  have hγj0 : 0 ≤ γ ^ j := pow_nonneg hγ0 j
  have hden : 0 < Ei - P.E0 + 1 := by linarith
  calc Ecirc P ψ0 (R.C j) - P.E0 ≤ (Ei - P.E0) * γ ^ j := hb
    _ ≤ (Ei - P.E0 + 1) * γ ^ j := by nlinarith
    _ < (Ei - P.E0 + 1) * (θ / (Ei - P.E0 + 1)) := mul_lt_mul_of_pos_left hγj hden
    _ = θ := by field_simp


open Adapt in
/-- Proposition 3 for an ADAPT run (`ψ_j = C_j|0⟩`, `E_j^circ = Ecirc`), depolarizing channel. -/
theorem prop3_depolarizing_run {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p : ℕ}
    (R : Run P pool Λ ψ0 p) (M : Shots.ShotModel Z ↥(Finset.Icc 1 p))
    {S0 : Finset Z} (hS0 : S0.Nonempty) (hw0 : ∑ z ∈ S0, P.mu z < 1)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) {n : ℕ} (hn : 1 ≤ n)
    (hq : ∀ (j : ↥(Finset.Icc 1 p)) z, Shots.q M j z
      = f ^ (j : ℕ) * ‖R.C j ψ0 z‖ ^ 2 + (1 - f ^ (j : ℕ)) * (1 / (2 : ℝ) ^ n))
    {pstar : ℕ} (hps1 : 1 ≤ pstar) (hpsp : pstar ≤ p)
    (hE : Ecirc P ψ0 (R.C pstar) - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width))
    {N : ℕ} (hN1 : Nstar P (betaStar f pstar S0 (R.C pstar ψ0)) ≤ N)
    (hN2 : (N : ℝ) ≤ (1 - f) * ((2 : ℝ) ^ n - 1) * Real.log 2 / f)
    (hp1 : p1 f N ≤ p) :
    Shots.expect M (fun _ => N) (fun ω => ES P.H (Shots.retained S0 ω))
      < Shots.expect (M.single ⟨p, Finset.mem_Icc.mpr ⟨le_trans hps1 hpsp, le_rfl⟩⟩)
          (fun _ : Unit => p * N) (fun ω => ES P.H (Shots.retained S0 ω)) :=
  prop3_depolarizing P M hS0 hw0 hf0 hf1 hn (fun j => R.C j ψ0)
    (fun _j _ hj => R.state_unit hj) hq hps1 hpsp hE hN1 hN2 hp1

open Adapt in
/-- Proposition 3, modified channel, for an ADAPT run. -/
theorem prop3_modified_run {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p : ℕ}
    (R : Run P pool Λ ψ0 p) (M : Shots.ShotModel Z ↥(Finset.Icc 1 p))
    {S0 : Finset Z} (hS0 : S0.Nonempty) (hw0 : ∑ z ∈ S0, P.mu z < 1)
    {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hq : ∀ (j : ↥(Finset.Icc 1 p)) z, Shots.q M j z = f ^ (j : ℕ) * ‖R.C j ψ0 z‖ ^ 2)
    {pstar : ℕ} (hps1 : 1 ≤ pstar) (hpsp : pstar ≤ p)
    (hE : Ecirc P ψ0 (R.C pstar) - P.E0 < P.gap ^ 2 * (1 - ∑ z ∈ S0, P.mu z) / (8 * P.width))
    {N : ℕ} (hN1 : Nstar P (betaStar f pstar S0 (R.C pstar ψ0)) ≤ N)
    (hp1 : p1 f N ≤ p) :
    Shots.expect M (fun _ => N) (fun ω => ES P.H (Shots.retained S0 ω))
      < Shots.expect (M.single ⟨p, Finset.mem_Icc.mpr ⟨le_trans hps1 hpsp, le_rfl⟩⟩)
          (fun _ : Unit => p * N) (fun ω => ES P.H (Shots.retained S0 ω)) :=
  prop3_modified P M hS0 hw0 hf0 hf1 (fun j => R.C j ψ0)
    (fun _j _ hj => R.state_unit hj) hq hps1 hpsp hE hN1 hp1

end main
end DepolarizingProp
end ASQCI
