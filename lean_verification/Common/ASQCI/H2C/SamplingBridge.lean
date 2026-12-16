import ASQCI.H2C.Basic
import ASQCI.H2.Proposition2

/-!
# H₂ chain: sampling bridge

Noiseless no-hit sums of the sampled circuits `C_0, …, C_m` (product states `prodState (φ j)`) equal
`omitW` of exactly the product forms `fp`, `fs j` of `pooling_threshold_optimal`, in the relabeled
paired coordinates `zcr σ x = zc (x ∘ σ⁻¹)` (`σ` = the corrected-molecule order `ord`, `θ j r = φ j (σ r)`).
Generic in `s, N0, N` and the allocation `a` (`a 0 = N0`, `a 1 = N - N0`, else `0`), with `N0 ≤ N`
and `s = sin² θ_s` as hypotheses; the integrator instantiates them with `sSeed`, `N0f`, `Ntot`, `alloc`.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Real

namespace ASQCI
namespace H2C
namespace SamplingBridge

variable {m : ℕ}

/-- paired configuration in relabeled coordinates: molecule `σ r` carries bit `x r` -/
noncomputable def zcr (σ : Fin m ≃ Fin m) (x : Fin m → Bool) : Cfg m := zc (x ∘ σ.symm)

theorem zcr_injective (σ : Fin m ≃ Fin m) : Function.Injective (zcr σ) := by
  intro x y h
  have h1 := zc_injective h
  funext r
  have := congrFun h1 (σ r)
  simpa using this

theorem range_zcr (σ : Fin m ≃ Fin m) : Set.range (zcr σ) = Set.range (zc (m := m)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨b ∘ σ, by simp [zcr, Function.comp_assoc]⟩

theorem zcr_mem_S0 (σ : Fin m ≃ Fin m) (x : Fin m → Bool) :
    zcr σ x ∈ S0 m ↔ x = fun _ => false := by
  simp only [S0, Finset.mem_singleton]
  constructor
  · intro h
    have := zc_injective h
    funext r
    have := congrFun this (σ r)
    simpa using this
  · rintro rfl; rfl

/-- (a) coordinates of a product state, squared -/
theorem norm_sq_prodState_zc (φ : Fin m → ℝ) (b : Fin m → Bool) :
    ‖prodState φ (zc b)‖ ^ 2 = ∏ r, (if b r then sin (φ r) ^ 2 else cos (φ r) ^ 2) := by
  rw [prodState_apply_zc, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  cases b r <;> simp [H2Pair.eta]

theorem norm_sq_prodState_zcr (σ : Fin m ≃ Fin m) (φ : Fin m → ℝ) (x : Fin m → Bool) :
    ‖prodState φ (zcr σ x)‖ ^ 2 = ∏ r, (if x r then sin (φ (σ r)) ^ 2 else cos (φ (σ r)) ^ 2) := by
  unfold zcr
  rw [norm_sq_prodState_zc]
  rw [← Equiv.prod_comp σ]
  simp

theorem sin_sq_pi_div_four : sin (π / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem cos_sq_pi_div_four : cos (π / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem card_filter_not_lt {j : ℕ} (hj : j ≤ m) :
    (univ.filter (fun r : Fin m => ¬ r.val < j)).card = m - j := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun r : Fin m => r.val < j)
  have h2 : (univ.filter (fun r : Fin m => r.val < j)).card = min m j := Fin.card_filter_val_lt
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega


/-- circuit `C_0`: `ψ_0` in relabeled coordinates is the `circ0` of the product forms -/
theorem q_zero_form (hm : 0 < m) (σ : Fin m ≃ Fin m) (h0 : σ ⟨0, hm⟩ = ⟨0, hm⟩) (EB EA J : ℝ)
    (x : Fin m → Bool) :
    ‖psiInit EB EA J m (zcr σ x)‖ ^ 2 =
      ASQCI.H2Group.circ0 ⟨0, hm⟩ (sin (H2Pair.ths EB EA J) ^ 2) (ASQCI.H2Alloc.um m) x := by
  unfold psiInit
  rw [norm_sq_prodState_zcr, ← Finset.mul_prod_erase univ _ (mem_univ (⟨0, hm⟩ : Fin m))]
  have hrest : ∏ r ∈ univ.erase (⟨0, hm⟩ : Fin m),
      (if x r then sin (phiInit EB EA J (σ r)) ^ 2 else cos (phiInit EB EA J (σ r)) ^ 2)
        = (1 / 2 : ℝ) ^ (m - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℝ))]
    · simp [Finset.card_erase_of_mem]
    · intro r hr
      have hr0 : r ≠ ⟨0, hm⟩ := (mem_erase.1 hr).1
      have h1 : (σ r).val ≠ 0 := fun h => hr0 (σ.injective (by rw [h0]; exact Fin.ext h))
      have hp : phiInit EB EA J (σ r) = π / 4 := by simp [phiInit, h1]
      rw [hp]; split_ifs
      exacts [sin_sq_pi_div_four, cos_sq_pi_div_four]
  rw [hrest]
  unfold ASQCI.H2Group.circ0 ASQCI.H2Alloc.um
  have h00 : phiInit EB EA J (σ ⟨0, hm⟩) = H2Pair.ths EB EA J := by simp [phiInit, h0]
  rw [h00, one_div_pow, mul_comm]
  congr 1
  split_ifs
  · rfl
  · linarith [sin_sq_add_cos_sq (H2Pair.ths EB EA J)]

/-- circuits `C_j`, `1 ≤ j ≤ m` -/
theorem q_succ_form (σ : Fin m ≃ Fin m) (φ : Fin m → ℝ) {j : ℕ} (hj : j ≤ m)
    (hφ : ∀ r : Fin m, ¬ r.val < j → φ (σ r) = π / 4) (x : Fin m → Bool) :
    ∏ r, (if x r then sin (φ (σ r)) ^ 2 else cos (φ (σ r)) ^ 2)
      = ASQCI.H2Group.circProb m j (fun r => sin (φ (σ r)) ^ 2) x := by
  unfold ASQCI.H2Group.circProb
  have hf : ∀ r : Fin m, (if x r then sin (φ (σ r)) ^ 2 else cos (φ (σ r)) ^ 2) =
      (if r.val < j then (if x r = true then sin (φ (σ r)) ^ 2 else 1 - sin (φ (σ r)) ^ 2) else 1) *
        (if r.val < j then (1 : ℝ) else 1 / 2) := by
    intro r
    by_cases hr : r.val < j
    · have := sin_sq_add_cos_sq (φ (σ r))
      by_cases hx : x r = true
      · simp [hr, hx]
      · simp [hr, hx]; linarith
    · rw [hφ r hr]
      by_cases hx : x r = true <;>
        simp only [hx, hr, ↓reduceIte, sin_sq_pi_div_four, cos_sq_pi_div_four, one_mul, Bool.false_eq_true]
  rw [Finset.prod_congr rfl (fun r _ => hf r), Finset.prod_mul_distrib]
  have hB : ∏ r : Fin m, (if r.val < j then (1 : ℝ) else 1 / 2) = (1 / 2) ^ (m - j) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
    rw [card_filter_not_lt hj]
  have h2 : (2 : ℝ) ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add]; congr 1; omega
  have h3 : ((1 : ℝ) / 2) ^ (m - j) = 2 ^ j / 2 ^ m := by
    rw [one_div_pow, h2]; field_simp
  rw [hB, h3]
  exact mul_comm _ _


theorem omitW_ite_compl (S : Finset (Cfg m)) (f : Cfg m → ℝ) (v : EuclideanSpace ℂ (Cfg m)) :
    ASQCI.H2Pert.omitW (fun z => if z ∈ S then 0 else f z) v = ∑ z ∈ Sᶜ, f z * ‖v z‖ ^ 2 := by
  unfold ASQCI.H2Pert.omitW
  rw [← Finset.sum_compl_add_sum S]
  have h1 : ∑ z ∈ S, (if z ∈ S then (0:ℝ) else f z) * ‖v z‖ ^ 2 = 0 :=
    Finset.sum_eq_zero (fun z hz => by simp [hz])
  rw [h1, add_zero]
  exact Finset.sum_congr rfl (fun z hz => by
    have : z ∉ S := by simpa using hz
    simp [this])

/-- **Sampling bridge**: the noiseless no-hit sums of the circuits `C_0, …, C_m` are the `omitW` sums of the product forms `fp`, `fs j`. -/
theorem sampling_bridge {EB EA J : ℝ} (hm : 2 ≤ m) (P : Setting (Cfg m)) (σ : Fin m ≃ Fin m)
    (h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩) (φ : ℕ → Fin m → ℝ)
    (hφ : ∀ j ≤ m, ∀ r : Fin m, r ∉ (σ : Fin m → Fin m) '' {i : Fin m | i.val < j} →
      φ j r = phiInit EB EA J r)
    (M : Shots.ShotModel (Cfg m) (Fin (m + 1)))
    (hM : ∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖prodState (φ i.val) z‖ ^ 2)
    {s : ℝ} (hs : s = sin (H2Pair.ths EB EA J) ^ 2) {N0 N : ℕ} (hN : N0 ≤ N)
    (a : Fin (m + 1) → ℕ) (ha0 : a ⟨0, by omega⟩ = N0) (ha1 : a ⟨1, by omega⟩ = N - N0)
    (har : ∀ i : Fin (m + 1), i.val ≠ 0 → i.val ≠ 1 → a i = 0) :
    ∃ (fp : Cfg m → ℝ) (fs : ℕ → Cfg m → ℝ),
      (∀ z, 0 ≤ fp z ∧ fp z ≤ 1) ∧ (∀ j z, 0 ≤ fs j z ∧ fs j z ≤ 1) ∧
      Shots.Mpool M a (S0 m) P.mu = ASQCI.H2Pert.omitW fp P.g ∧
      (∀ j : Fin (m + 1), ∑ z ∈ (S0 m)ᶜ, P.mu z * (1 - Shots.q M j z) ^ (∑ i, a i)
          = ASQCI.H2Pert.omitW (fs j.val) P.g) ∧
      (∀ x, fp (zcr σ x) = if x = (fun _ => false) then 0 else
        (1 - ASQCI.H2Group.circ0 ⟨0, by omega⟩ s (ASQCI.H2Alloc.um m) x) ^ N0 *
        (1 - ASQCI.H2Group.circProb m 1 (fun r => sin (φ 1 (σ r)) ^ 2) x) ^ (N - N0)) ∧
      (∀ x, fs 0 (zcr σ x) = if x = (fun _ => false) then 0 else
        (1 - ASQCI.H2Group.circ0 ⟨0, by omega⟩ s (ASQCI.H2Alloc.um m) x) ^ N) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (zcr σ x) = if x = (fun _ => false) then 0 else
        (1 - ASQCI.H2Group.circProb m j (fun r => sin (φ j (σ r)) ^ 2) x) ^ N) := by
  have hm0 : 0 < m := by omega
  -- probabilities lie in [0,1]
  have hq01 : ∀ (i : Fin (m + 1)) z, 0 ≤ Shots.q M i z ∧ Shots.q M i z ≤ 1 := by
    intro i z
    refine ⟨M.nonneg _ _, ?_⟩
    have := Finset.single_le_sum (f := fun o => M.P i o) (fun o _ => M.nonneg i o)
      (Finset.mem_univ (some z))
    simp only [M.sum_one i] at this
    exact this
  have hsum : ∑ i, a i = N := by
    rw [Finset.sum_eq_add_of_mem (⟨0, by omega⟩ : Fin (m + 1)) ⟨1, by omega⟩ (mem_univ _) (mem_univ _)
      (by simp [Fin.ext_iff])]
    · rw [ha0, ha1]; omega
    · intro c _ hc
      exact har c (fun h => hc.1 (Fin.ext h)) (fun h => hc.2 (Fin.ext h))
  -- circuit 0
  have hφ0 : φ 0 = phiInit EB EA J := funext (fun r => hφ 0 (Nat.zero_le _) r (by simp))
  have hq0 : ∀ x, Shots.q M ⟨0, by omega⟩ (zcr σ x) =
      ASQCI.H2Group.circ0 ⟨0, hm0⟩ s (ASQCI.H2Alloc.um m) x := by
    intro x
    unfold Shots.q
    rw [hM, hφ0, hs]
    exact q_zero_form hm0 σ h0 EB EA J x
  have hqj : ∀ j (hjm : j ≤ m), 1 ≤ j → ∀ x, Shots.q M ⟨j, by omega⟩ (zcr σ x) =
      ASQCI.H2Group.circProb m j (fun r => sin (φ j (σ r)) ^ 2) x := by
    intro j hjm hj1 x
    unfold Shots.q
    rw [hM, norm_sq_prodState_zcr]
    refine q_succ_form σ (φ j) hjm (fun r hr => ?_) x
    have hr' : r ∉ ({i : Fin m | i.val < j}) := hr
    have hnot : σ r ∉ (σ : Fin m → Fin m) '' {i : Fin m | i.val < j} := by
      rintro ⟨i, hi, hie⟩
      exact hr' (by rw [σ.injective hie] at hi; exact hi)
    rw [hφ j hjm _ hnot]
    have hne : (σ r).val ≠ 0 := by
      intro h
      have : σ r = σ ⟨0, hm0⟩ := by rw [h0]; exact Fin.ext h
      have := σ.injective this
      have := congrArg Fin.val this
      simp at this
      omega
    simp [phiInit, hne]
  have hb : ∀ (i : Fin (m + 1)) z, 0 ≤ 1 - Shots.q M i z ∧ 1 - Shots.q M i z ≤ 1 := fun i z =>
    ⟨by linarith [(hq01 i z).2], by linarith [(hq01 i z).1]⟩
  -- definitions
  refine ⟨fun z => if z ∈ S0 m then 0 else ∏ i, (1 - Shots.q M i z) ^ (a i),
    fun j z => if hj : j < m + 1 then (if z ∈ S0 m then 0 else (1 - Shots.q M ⟨j, hj⟩ z) ^ N) else 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨Finset.prod_nonneg (fun i _ => pow_nonneg (hb i z).1 _),
        Finset.prod_le_one₀ (fun i _ => pow_nonneg (hb i z).1 _)
          (fun i _ => pow_le_one₀ (hb i z).1 (hb i z).2)⟩
  · intro j z
    dsimp only
    split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨pow_nonneg (hb _ z).1 _, pow_le_one₀ (hb _ z).1 (hb _ z).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · unfold Shots.Mpool
    rw [omitW_ite_compl]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [mul_comm]; rfl
  · intro j
    rw [hsum]
    have e : (fun z : Cfg m => (if hj : j.val < m + 1 then (if z ∈ S0 m then (0:ℝ)
        else (1 - Shots.q M ⟨j.val, hj⟩ z) ^ N) else 0)) =
        fun z => if z ∈ S0 m then 0 else (1 - Shots.q M j z) ^ N := by
      funext z; simp [j.2]
    show _ = ASQCI.H2Pert.omitW (fun z : Cfg m => (if hj : j.val < m + 1 then (if z ∈ S0 m then (0:ℝ)
        else (1 - Shots.q M ⟨j.val, hj⟩ z) ^ N) else 0)) P.g
    rw [e, omitW_ite_compl]
    exact Finset.sum_congr rfl (fun z _ => by rw [mul_comm]; rfl)
  · intro x
    dsimp only
    by_cases hx : x = fun _ => false
    · rw [ite_eq_left ((zcr_mem_S0 σ x).2 hx), ite_eq_left hx]
    · rw [ite_eq_right (fun h => hx ((zcr_mem_S0 σ x).1 h)), ite_eq_right hx]
      rw [Finset.prod_eq_mul_of_mem (⟨0, by omega⟩ : Fin (m + 1)) ⟨1, by omega⟩ (mem_univ _) (mem_univ _)
        (by simp [Fin.ext_iff])]
      · rw [ha0, ha1, hq0, hqj 1 (by omega) le_rfl]
      · intro c _ hc
        rw [har c (fun h => hc.1 (Fin.ext h)) (fun h => hc.2 (Fin.ext h)), pow_zero]
  · intro x
    dsimp only
    rw [dite_eq_left (by omega)]
    by_cases hx : x = fun _ => false
    · rw [ite_eq_left ((zcr_mem_S0 σ x).2 hx), ite_eq_left hx]
    · rw [ite_eq_right (fun h => hx ((zcr_mem_S0 σ x).1 h)), ite_eq_right hx, hq0]
  · intro j hj1 hjm x
    dsimp only
    rw [dite_eq_left (by omega)]
    by_cases hx : x = fun _ => false
    · rw [ite_eq_left ((zcr_mem_S0 σ x).2 hx), ite_eq_left hx]
    · rw [ite_eq_right (fun h => hx ((zcr_mem_S0 σ x).1 h)), ite_eq_right hx, hqj j hjm hj1]

end SamplingBridge
end H2C
end ASQCI
