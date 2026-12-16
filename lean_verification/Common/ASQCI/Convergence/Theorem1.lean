import Mathlib
import ASQCI.Core.Setting
import ASQCI.Spectral.EnergyOmittedWeight
import ASQCI.Adapt.Lemma1
import ASQCI.Convergence.Elementary
import ASQCI.Convergence.FidelityBound
import ASQCI.Sampling.Shots

open scoped InnerProductSpace ComplexOrder
open Finset

/-!
# Theorem 1: expected error of pooled ASQCI

`expected_error_bound` gives an explicit bound, for every `p ≥ 1`, on `E[E_p^ASQCI - E_0]` for a run of
Algorithm 2 under the pool condition and the sampling condition `q_j(z) ≥ F_j |⟨z|ψ_j⟩|²`:
the bound is the sum of a `1/p` term and an `e^{-cp}` term with
`c = κ(E_1 - E_init)/(2Λ)`.  The proof bounds the expected error by `W` times the expected omitted
weight (Lemma 2), compares the miss probabilities with the window-averaged amplitudes
`π_z = (1/m) ∑_{j∈J} |⟨z|ψ_j⟩|²` over `J = [⌊p/2⌋+1, p]`, and controls
`∑_z (√μ_z - √π_z)²` through the fidelity bound and the linear convergence of Lemma 1.
`theorem1_bigO` states the resulting `O(e^{-cp} + 1/p)` rate; almost-sure convergence is in
`Theorem1AlmostSure`.
-/

namespace ASQCI
namespace Theorem1

/-- Miss probability of a configuration over a sub-window `Jf` of circuits:
`∏_i (1-q_i)^N ≤ exp(-N ∑_{i∈Jf} q_i)`. -/
lemma prod_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (Jf : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (N : ℕ) :
    ∏ i, (1 - q i) ^ N ≤ Real.exp (-((N : ℝ) * ∑ i ∈ Jf, q i)) := by
  have h1 : ∏ i, (1 - q i) ^ N = (∏ i ∈ univ \ Jf, (1 - q i) ^ N) * ∏ i ∈ Jf, (1 - q i) ^ N :=
    (Finset.prod_sdiff (Finset.subset_univ Jf)).symm
  have h2 : ∏ i ∈ univ \ Jf, (1 - q i) ^ N ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (by linarith [hq1 i]) _)
      (fun i _ => pow_le_one₀ (by linarith [hq1 i]) (by linarith [hq0 i]))
  have h3 : ∏ i ∈ Jf, (1 - q i) ^ N ≤ ∏ i ∈ Jf, Real.exp (-((N : ℝ) * q i)) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (by linarith [hq1 i]) _)
      (fun i _ => Elementary.one_sub_pow_le_exp (q i) N (hq1 i))
  have h4 : ∏ i ∈ Jf, Real.exp (-((N : ℝ) * q i)) = Real.exp (-((N : ℝ) * ∑ i ∈ Jf, q i)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have h5 : 0 ≤ ∏ i ∈ Jf, (1 - q i) ^ N :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (by linarith [hq1 i]) _)
  calc _ = _ := h1
    _ ≤ 1 * ∏ i ∈ Jf, (1 - q i) ^ N := mul_le_mul_of_nonneg_right h2 h5
    _ ≤ _ := by rw [one_mul, ← h4]; exact h3

/-- Reindexing of the window sum: circuits `i : Fin p` with `⌊p/2⌋+1 ≤ i+1` correspond to
`j ∈ [⌊p/2⌋+1, p]`. -/
lemma sum_window {α : Type*} [AddCommMonoid α] (f : ℕ → α) (p : ℕ) :
    ∑ i ∈ (univ : Finset (Fin p)).filter (fun i => p / 2 + 1 ≤ i.val + 1), f (i.val + 1)
      = ∑ j ∈ Finset.Icc (p / 2 + 1) p, f j := by
  refine Finset.sum_nbij (fun i => i.val + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_Icc]; have := i.2; omega
  · intro a _ b _ h; exact Fin.ext (by simpa using h)
  · intro j hj
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; omega
    · simp only; omega
  · intro i _; rfl


open Shots in
/-- Per-configuration step: `μ e^{-Tπ} ≤ [μ≠0] 2/(eT) + 2 (√μ-√π)²`. -/
lemma pointwise (mu pi T : ℝ) (hmu : 0 ≤ mu) (hpi : 0 ≤ pi) (hT : 0 < T) :
    mu * Real.exp (-(T * pi)) ≤
      (if mu ≠ 0 then 2 / (Real.exp 1 * T) else 0) + 2 * (Real.sqrt mu - Real.sqrt pi) ^ 2 := by
  have hd : 0 ≤ 2 * (Real.sqrt mu - Real.sqrt pi) ^ 2 := by positivity
  by_cases h : mu = 0
  · subst h; simp
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
    have ha := Elementary.mu_le_two_pi_add mu pi hmu hpi
    have he0 : 0 < Real.exp (-(T * pi)) := Real.exp_pos _
    have he1 : Real.exp (-(T * pi)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hb := Elementary.mul_exp_neg_le T pi hT hpi
    calc mu * Real.exp (-(T * pi)) ≤ (2 * pi + 2 * (Real.sqrt mu - Real.sqrt pi) ^ 2) * Real.exp (-(T * pi)) :=
          mul_le_mul_of_nonneg_right ha he0.le
      _ = 2 * (pi * Real.exp (-(T * pi))) + 2 * (Real.sqrt mu - Real.sqrt pi) ^ 2 * Real.exp (-(T * pi)) := by ring
      _ ≤ 2 * (1 / (Real.exp 1 * T)) + 2 * (Real.sqrt mu - Real.sqrt pi) ^ 2 * 1 := by
          gcongr
      _ = _ := by ring


/-- `Shots.omittedOf` is the sum of `mu` over the complement. -/
lemma omittedOf_eq_compl {Z : Type*} [Fintype Z] [DecidableEq Z] (mu : Z → ℝ) (T : Finset Z) :
    Shots.omittedOf mu T = ∑ z ∈ Tᶜ, mu z := by
  unfold Shots.omittedOf
  have : Tᶜ = univ.filter (fun z => z ∉ T) := by ext; simp
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun z _ => by split_ifs <;> simp_all)

open Shots Adapt in
/-- **Theorem 1, explicit expectation bound** (for every `p ≥ 1`). -/
theorem expected_error_bound
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p : ℕ}
    (R : Run P pool Λ ψ0 p) {κ : ℝ} (hκ : R.PoolCondition κ)
    (hlt : Ecirc P ψ0 (R.C 0) < P.E1) (hp : 1 ≤ p)
    (M : ShotModel Z (Fin p)) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → j ≤ p → Fmin ≤ F j)
    (hq : ∀ (i : Fin p) (z : Z), F (i.val + 1) * ‖(R.C (i.val + 1) ψ0) z‖ ^ 2 ≤ q M i z) :
    Shots.expect M (fun _ => N) (fun ω => ES P.H (retained S0 ω) - P.E0) ≤
      4 * P.width * ((univ.filter (fun z => P.g z ≠ 0)).card : ℝ) / (Real.exp 1 * N * Fmin * p)
      + 4 * P.width * (Ecirc P ψ0 (R.C 0) - P.E0) / P.gap *
          Real.exp (-(κ * (P.E1 - Ecirc P ψ0 (R.C 0)) / (2 * Λ) * p)) := by
  classical
  obtain ⟨⟨hγ0, hγ1⟩, hE⟩ := R.lemma1 hκ hlt
  set Einit := Ecirc P ψ0 (R.C 0) with hEinit
  set γ := 1 - κ * (P.E1 - Einit) / Λ with hγ
  have hΛ := R.Λ_pos
  have hΔ := P.gap_pos
  have hW := P.width_pos
  have hmN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he0 : 0 ≤ Einit - P.E0 := (hE 0 (Nat.zero_le _)).1
  obtain ⟨hs, hm, hpm⟩ := Elementary.window_arith p hp
  set m := p - (p / 2 + 1) + 1 with hmdef
  set J := Finset.Icc (p / 2 + 1) p with hJ
  have hJcard : J.card = m := by simp [hJ, hmdef]; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpm' : (p : ℝ) ≤ 2 * m := by exact_mod_cast hpm
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  set T : ℝ := N * Fmin * m with hT
  have hTpos : 0 < T := by positivity
  have hJp : ∀ j ∈ J, 1 ≤ j ∧ j ≤ p := by
    intro j hj; simp only [hJ, Finset.mem_Icc] at hj; omega
  -- phases
  have hphase : ∀ j, ∃ θ : ℂ, j ≤ p → ‖θ‖ = 1 ∧
      ‖θ • R.C j ψ0 - P.g‖ ^ 2 ≤ 2 * (qf P.H (R.C j ψ0) - P.E0) / P.gap := by
    intro j
    by_cases h : j ≤ p
    · obtain ⟨θ, h1, -, h3⟩ := P.fidelity_bound (R.C j ψ0) (R.state_unit h)
      exact ⟨θ, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose θ hθ using hphase
  set π : Z → ℝ := fun z => (∑ j ∈ J, ‖(R.C j ψ0) z‖ ^ 2) / m with hπ
  have hπ0 : ∀ z, 0 ≤ π z := fun z => by positivity
  -- Step 1
  have e1 : ∀ z, ∑ j ∈ J, ‖θ j * (R.C j ψ0) z‖ ^ 2 = ∑ j ∈ J, ‖(R.C j ψ0) z‖ ^ 2 := by
    intro z; refine Finset.sum_congr rfl fun j hj => ?_
    rw [norm_mul, (hθ j (hJp j hj).2).1, one_mul]
  have e2 : ∀ j ∈ J, ∑ z, ‖θ j * (R.C j ψ0) z - P.g z‖ ^ 2
      ≤ 2 * (Einit - P.E0) / P.gap * γ ^ j := by
    intro j hj
    have hj' := (hJp j hj).2
    have h1 := (hθ j hj').2
    have h2 := EuclideanSpace.norm_sq_eq (θ j • R.C j ψ0 - P.g)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    refine h1.trans ?_
    have h3 := (hE j hj').2
    have h4 : qf P.H (R.C j ψ0) = Ecirc P ψ0 (R.C j) := rfl
    rw [h4]
    calc 2 * (Ecirc P ψ0 (R.C j) - P.E0) / P.gap ≤ 2 * ((Einit - P.E0) * γ ^ j) / P.gap :=
          div_le_div_of_nonneg_right (by linarith) hΔ.le
      _ = _ := by ring
  have step1 : ∑ z, (Real.sqrt (P.mu z) - Real.sqrt (π z)) ^ 2
      ≤ 2 * (Einit - P.E0) / P.gap * γ ^ ((p : ℝ) / 2) := by
    have key := Elementary.sum_sq_sqrt_sub_le (Z := Z) m J hJcard hm
      (fun j z => θ j * (R.C j ψ0) z) (fun z => P.g z)
    simp only [e1] at key
    have hgeo := Elementary.window_geom_sum γ hγ0 hγ1.le p hp
    have hsum : (∑ j ∈ J, ∑ z, ‖θ j * (R.C j ψ0) z - P.g z‖ ^ 2) / m
        ≤ 2 * (Einit - P.E0) / P.gap * γ ^ ((p : ℝ) / 2) := by
      calc _ ≤ (∑ j ∈ J, 2 * (Einit - P.E0) / P.gap * γ ^ j) / m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum e2) hmR.le
        _ = 2 * (Einit - P.E0) / P.gap * ((∑ j ∈ J, γ ^ j) / m) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (by positivity)
    refine le_trans (le_of_eq ?_) (key.trans hsum)
    refine Finset.sum_congr rfl fun z _ => ?_
    rfl
  -- Step 2: miss probability
  have hqle : ∀ (i : Fin p) (z : Z), q M i z ≤ 1 := by
    intro i z
    have h1 := M.sum_one i
    calc q M i z ≤ ∑ o, M.P i o :=
          Finset.single_le_sum (f := M.P i) (fun o _ => M.nonneg i o) (Finset.mem_univ _)
      _ = 1 := h1
  have hq0 : ∀ (i : Fin p) (z : Z), 0 ≤ q M i z := fun i z => M.nonneg i _
  set Jf : Finset (Fin p) := (univ : Finset (Fin p)).filter (fun i => p / 2 + 1 ≤ i.val + 1) with hJf
  have step2 : ∀ z, ∏ i, (1 - q M i z) ^ N ≤ Real.exp (-(T * π z)) := by
    intro z
    refine (prod_le_exp Jf (fun i => q M i z) (fun i => hq0 i z) (fun i => hqle i z) N).trans ?_
    apply Real.exp_le_exp.mpr
    have h1 : Fmin * ∑ j ∈ J, ‖(R.C j ψ0) z‖ ^ 2 ≤ ∑ i ∈ Jf, q M i z := by
      rw [hJ, ← sum_window (fun j => ‖(R.C j ψ0) z‖ ^ 2) p, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : p / 2 + 1 ≤ i.val + 1 := by simpa [hJf] using hi
      have := hF (i.val + 1) (by omega) (by have := i.2; omega)
      exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans (hq i z)
    have h2 : T * π z = N * (Fmin * ∑ j ∈ J, ‖(R.C j ψ0) z‖ ^ 2) := by
      simp only [hT, hπ]; field_simp
    rw [h2]
    have : (N : ℝ) * (Fmin * ∑ j ∈ J, ‖(R.C j ψ0) z‖ ^ 2) ≤ N * ∑ i ∈ Jf, q M i z :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- Step 3: expectation
  have hw : ∀ ω : Omega Z (fun _ : Fin p => N), 0 ≤ weight M (fun _ => N) ω := fun ω =>
    Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ => M.nonneg _ _
  have step3 : Shots.expect M (fun _ => N) (fun ω => ES P.H (retained S0 ω) - P.E0)
      ≤ P.width * Mpool M (fun _ => N) S0 P.mu := by
    rw [← expect_omitted M (fun _ => N) S0 P.mu]
    unfold Shots.expect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw ω)
    beta_reduce
    rw [omittedOf_eq_compl]
    exact P.lemma2_upper (hS0.mono (subset_retained S0 ω))
  -- Step 4
  have step4 : Mpool M (fun _ => N) S0 P.mu ≤ ∑ z, P.mu z * Real.exp (-(T * π z)) := by
    unfold Mpool
    calc _ ≤ ∑ z ∈ S0ᶜ, P.mu z * Real.exp (-(T * π z)) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (step2 z) (P.mu_nonneg z)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun z _ _ => mul_nonneg (P.mu_nonneg z) (Real.exp_pos _).le)
  set Lr : ℝ := ((univ.filter (fun z => P.g z ≠ 0)).card : ℝ) with hLr
  have hmu_ne : ∀ z, P.mu z ≠ 0 ↔ P.g z ≠ 0 := by
    intro z; unfold Setting.mu; simp
  have step5 : ∑ z, P.mu z * Real.exp (-(T * π z))
      ≤ Lr * (2 / (Real.exp 1 * T)) + 2 * ∑ z, (Real.sqrt (P.mu z) - Real.sqrt (π z)) ^ 2 := by
    calc _ ≤ ∑ z, ((if P.mu z ≠ 0 then 2 / (Real.exp 1 * T) else 0)
            + 2 * (Real.sqrt (P.mu z) - Real.sqrt (π z)) ^ 2) :=
          Finset.sum_le_sum fun z _ => pointwise _ _ T (P.mu_nonneg z) (hπ0 z) hTpos
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          have : ∑ z, (if P.mu z ≠ 0 then 2 / (Real.exp 1 * T) else 0)
              = ∑ z, (if P.g z ≠ 0 then 2 / (Real.exp 1 * T) else 0) :=
            Finset.sum_congr rfl fun z _ => by simp only [hmu_ne]
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Final arithmetic
  have hLr0 : 0 ≤ Lr := Nat.cast_nonneg _
  have hc : 2 * (κ * (P.E1 - Einit) / (2 * Λ)) = κ * (P.E1 - Einit) / Λ := by field_simp
  have hγc : γ = 1 - 2 * (κ * (P.E1 - Einit) / (2 * Λ)) := by rw [hc]
  have hκ0 : 0 < κ := hκ.1
  have hfrac0 : 0 ≤ κ * (P.E1 - Einit) / Λ := by
    have : 0 < P.E1 - Einit := by linarith
    positivity
  have hd := Elementary.one_sub_two_mul_rpow_le_exp (κ * (P.E1 - Einit) / (2 * Λ)) p
    (by rw [hc]; exact hfrac0) (by rw [hc]; linarith) hpR.le
  rw [← hγc] at hd
  have ha : 2 / (Real.exp 1 * T) ≤ 4 / (Real.exp 1 * N * Fmin * p) := by
    have h1 : 0 < Real.exp 1 * N * Fmin * p / 2 := by positivity
    have h2 : 2 / (Real.exp 1 * T) ≤ 2 / (Real.exp 1 * N * Fmin * p / 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) h1
      simp only [hT]
      have : Real.exp 1 * N * Fmin * p / 2 ≤ Real.exp 1 * N * Fmin * m := by
        have : 0 < Real.exp 1 * N * Fmin := by positivity
        nlinarith
      linarith
    refine h2.trans (le_of_eq ?_)
    field_simp; norm_num
  have hb : 2 * (2 * (Einit - P.E0) / P.gap * γ ^ ((p : ℝ) / 2))
      ≤ 4 * (Einit - P.E0) / P.gap *
          Real.exp (-(κ * (P.E1 - Einit) / (2 * Λ) * p)) := by
    have h0 : 0 ≤ 4 * (Einit - P.E0) / P.gap := by positivity
    calc _ = 4 * (Einit - P.E0) / P.gap * γ ^ ((p : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd h0
  calc Shots.expect M (fun _ => N) (fun ω => ES P.H (retained S0 ω) - P.E0)
      ≤ P.width * Mpool M (fun _ => N) S0 P.mu := step3
    _ ≤ P.width * (Lr * (2 / (Real.exp 1 * T)) + 2 * (2 * (Einit - P.E0) / P.gap * γ ^ ((p : ℝ) / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hW.le
        refine step4.trans (step5.trans ?_)
        have := mul_le_mul_of_nonneg_left step1 (by norm_num : (0:ℝ) ≤ 2)
        linarith
    _ ≤ P.width * (Lr * (4 / (Real.exp 1 * N * Fmin * p)) + 4 * (Einit - P.E0) / P.gap *
          Real.exp (-(κ * (P.E1 - Einit) / (2 * Λ) * p))) := by
        refine mul_le_mul_of_nonneg_left ?_ hW.le
        have := mul_le_mul_of_nonneg_left ha hLr0
        linarith
    _ = _ := by ring

open Shots Adapt in
/-- The expected error is nonnegative, so the `O(·)` statement below bounds a nonnegative quantity. -/
lemma expected_error_nonneg {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    (P : Setting Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ShotModel Z ι) (N : ι → ℕ)
    (S0 : Finset Z) (hS0 : S0.Nonempty) :
    0 ≤ Shots.expect M N (fun ω => ES P.H (retained S0 ω) - P.E0) := by
  unfold Shots.expect
  refine Finset.sum_nonneg fun ω _ => mul_nonneg
    (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ => M.nonneg _ _)
    (sub_nonneg.mpr (P.E0_le_ES (hS0.mono (subset_retained S0 ω))))

open Shots Adapt Filter Asymptotics in
/-- **Theorem 1, `O(e^{-cp} + 1/p)` form.**  A family (indexed by the number of iterations `p`) of
runs of Algorithm 2 with common `ψ0`, `C_0`, pool, `Λ`, `κ`; fixed shots-per-iteration `N ≥ 1`,
fidelities `F_j ≥ F_min > 0` (all `j ≥ 1`) and sampling distributions with `q_j(z) ≥ F_j|⟨z|ψ_j⟩|²`.
Then `E[E_p - E_0] = O(e^{-cp} + 1/p)` as `p → ∞` (`Asymptotics.IsBigO atTop`), with
`c = κ(E_1 - E_init)/(2Λ)`. -/
theorem theorem1_bigO
    {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
    {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (Einit : ℝ) (hEinit : ∀ p, Ecirc P ψ0 ((R p).C 0) = Einit) (hlt : Einit < P.E1)
    (M : ∀ p : ℕ, ShotModel Z (Fin p)) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → Fmin ≤ F j)
    (hq : ∀ (p : ℕ) (i : Fin p) (z : Z),
      F (i.val + 1) * ‖((R p).C (i.val + 1) ψ0) z‖ ^ 2 ≤ q (M p) i z) :
    (fun p : ℕ => Shots.expect (M p) (fun _ => N) (fun ω => ES P.H (retained S0 ω) - P.E0))
      =O[atTop] (fun p : ℕ => Real.exp (-(κ * (P.E1 - Einit) / (2 * Λ) * p)) + 1 / (p : ℝ)) := by
  set A : ℝ := 4 * P.width * ((univ.filter (fun z => P.g z ≠ 0)).card : ℝ)
    / (Real.exp 1 * N * Fmin) with hA
  set B : ℝ := 4 * P.width * (Einit - P.E0) / P.gap with hB
  have hΔ := P.gap_pos
  have hW := P.width_pos
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Einit - P.E0 := by
      have := (R 0).E0_le_energy (le_refl 0); rw [hEinit 0] at this; linarith
    rw [hB]; positivity
  have hA0 : 0 ≤ A := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    rw [hA]; positivity
  refine Asymptotics.IsBigO.of_bound (max A B) ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hb := expected_error_bound (R p) (hκ p) (by rw [hEinit p]; exact hlt) hp (M p) N hN S0 hS0
    F Fmin hFmin (fun j h1 _ => hF j h1) (hq p)
  rw [hEinit p] at hb
  have hnn := expected_error_nonneg P (M p) (fun _ => N) S0 hS0
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  refine hb.trans ?_
  have e1 : 4 * P.width * ((univ.filter (fun z => P.g z ≠ 0)).card : ℝ)
        / (Real.exp 1 * N * Fmin * p) = A * (1 / p) := by
    rw [hA]; field_simp
  rw [e1]
  have h1 : 0 ≤ 1 / (p : ℝ) := by positivity
  have h2 := Real.exp_pos (-(κ * (P.E1 - Einit) / (2 * Λ) * p))
  nlinarith [le_max_left A B, le_max_right A B, mul_le_mul_of_nonneg_right (le_max_left A B) h1,
    mul_le_mul_of_nonneg_right (le_max_right A B) h2.le]

end Theorem1
end ASQCI
