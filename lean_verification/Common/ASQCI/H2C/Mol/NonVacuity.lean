import ASQCI.H2C.Mol.VBound
import ASQCI.H2C.Mol.STO3G
import ASQCI.H2C.NonVacuity

/-!
# Non-vacuity of `prop2_sto3g` for the real STO-3G chain

* `Herm`: `HChain B ds d m` is Hermitian (adjoint of a ladder word is the reversed, flipped word;
  coefficient symmetries `h_pq = h_qp`, `(pr|qs) = (rp|sq)` are pointwise commutativity, no Fubini).
* `NVac.exists_setting_of_close`: a Hermitian matrix within `ε < gap/2` of a `Setting` is a `Setting`
  (Weyl-type argument on the lowest eigenspace).
* `prop2_sto3g_nonvacuous`: assembled from `V_bound`, `exists_setting_H0`, `exists_run`, `exists_shotModel`.
-/

open scoped InnerProductSpace RealInnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C
namespace Mol

namespace Herm

variable {m : ℕ}

/-- adjoint word -/
def adjW (w : List (Ladder m)) : List (Ladder m) := (w.map fun o => (!o.1, o.2)).reverse

lemma adjW_adjW (w : List (Ladder m)) : adjW (adjW w) = w := by
  unfold adjW
  simp [List.map_reverse, List.map_map, Function.comp_def]

lemma applyW_start (w : List (Ladder m)) (x : Occ m) (s : ℤ) :
    w.foldr applyLadder (some (x, s)) = (applyWord w x).map (fun p => (p.1, s * p.2)) := by
  induction w with
  | nil => simp [applyWord]
  | cons o w ih =>
    have h1 : applyWord (o :: w) x = applyLadder o (applyWord w x) := by simp [applyWord]
    rw [List.foldr_cons, ih, h1]
    cases hw : applyWord w x with
    | none => simp [applyLadder]
    | some z =>
      obtain ⟨x1, t⟩ := z
      simp only [applyLadder, Option.map_some]
      split_ifs with hc
      · rfl
      · simp [mul_assoc]

lemma below_update {x : Occ m} (p : SO m) (b : Bool) : below (Function.update x p b) p = below x p := by
  unfold below
  congr 1
  apply Finset.filter_congr
  intro q _
  by_cases hq : q = p
  · subst hq; simp
  · simp [hq]

lemma adj_word (w : List (Ladder m)) : ∀ (x x' : Occ m) (s : ℤ),
    applyWord w x = some (x', s) → applyWord (adjW w) x' = some (x, s) := by
  induction w with
  | nil =>
    intro x x' s h
    simp [applyWord] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [adjW, applyWord]
  | cons o w ih =>
    intro x x' s h
    have h1 : applyWord (o :: w) x = applyLadder o (applyWord w x) := by simp [applyWord]
    rw [h1] at h
    cases hw : applyWord w x with
    | none => rw [hw] at h; simp [applyLadder] at h
    | some z =>
      obtain ⟨x1, t⟩ := z
      rw [hw] at h
      simp only [applyLadder] at h
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hx', hs⟩ := h
      have hx1 : x1 o.2 = !o.1 := by revert hc; cases o.1 <;> cases x1 o.2 <;> simp
      have ihw := ih x x1 t hw
      have hadj : adjW (o :: w) = adjW w ++ [(!o.1, o.2)] := by
        simp [adjW]
      have : applyWord (adjW w ++ [(!o.1, o.2)]) x' = some (x, s) := by
        unfold applyWord
        rw [List.foldr_append, List.foldr_cons, List.foldr_nil]
        have hl : applyLadder (!o.1, o.2) (some (x', 1)) = some (x1, (-1) ^ below x1 o.2) := by
          simp only [applyLadder]
          have hxp : x' o.2 = o.1 := by rw [← hx']; simp
          have c2 : ¬ ((x' o.2 = true) = !o.1) := by
            rw [hxp]; cases o.1 <;> simp
          rw [ite_eq_right_iff.mpr (fun h => absurd h c2)]
          have e1 : Function.update x' o.2 (!o.1) = x1 := by
            rw [← hx']; funext q
            by_cases hq : q = o.2
            · subst hq; simp [hx1]
            · simp [hq]
          have e2 : below x' o.2 = below x1 o.2 := by
            rw [← hx', below_update]
          rw [e1, e2]; simp
        rw [hl, applyW_start]
        change (applyWord (adjW w) x1).map _ = _
        rw [ihw]
        simp [← hs, mul_comm]
      rw [hadj]; exact this

lemma adj_iff (w : List (Ladder m)) (x x' : Occ m) (s : ℤ) :
    applyWord w x = some (x', s) ↔ applyWord (adjW w) x' = some (x, s) := by
  constructor
  · exact adj_word w x x' s
  · intro h
    have := adj_word (adjW w) x' x s h
    rwa [adjW_adjW] at this

lemma wordMat_adj (w : List (Ladder m)) : (wordMat w)ᴴ = wordMat (adjW w) := by
  ext y x
  rw [Matrix.conjTranspose_apply]
  unfold wordMat
  cases h1 : applyWord w y.1 with
  | none =>
    cases h2 : applyWord (adjW w) x.1 with
    | none => simp
    | some z =>
      obtain ⟨y', s'⟩ := z
      by_cases hy : y' = y.1
      · have := (adj_iff w y.1 x.1 s').2 (by rw [← hy]; exact h2)
        rw [h1] at this; simp at this
      · simp [hy]
  | some z =>
    obtain ⟨x', s⟩ := z
    by_cases hx : x' = x.1
    · rw [hx] at h1
      have := (adj_iff w y.1 x.1 s).1 h1
      rw [this]
      simp [hx]
    · simp only [hx, ite_false, star_zero]
      cases h2 : applyWord (adjW w) x.1 with
      | none => simp
      | some z =>
        obtain ⟨y', s'⟩ := z
        by_cases hy : y' = y.1
        · have := (adj_iff w y.1 x.1 s').2 (by rw [← hy]; exact h2)
          rw [h1] at this
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          exact absurd this.1 hx
        · simp [hy]


theorem sqHam_herm {h : SpIdx m → SpIdx m → ℝ} {g : SpIdx m → SpIdx m → SpIdx m → SpIdx m → ℝ}
    (hh : ∀ p q, h p q = h q p) (hg : ∀ p r q s, g p r q s = g r p s q) :
    (sqHam h g).IsHermitian := by
  unfold Matrix.IsHermitian sqHam
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
  have e1 : (∑ p, ∑ q, ∑ σ : Fin 2, (h p q : ℂ) • wordMat [(true, so p σ), (false, so q σ)])ᴴ
      = ∑ p, ∑ q, ∑ σ : Fin 2, (h p q : ℂ) • wordMat [(true, so p σ), (false, so q σ)] := by
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, wordMat_adj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun σ _ => ?_
    simp [adjW, hh p q]
  have e2 : (∑ p, ∑ q, ∑ r, ∑ s, ∑ σ : Fin 2, ∑ τ : Fin 2,
      (g p r q s : ℂ) • wordMat [(true, so p σ), (true, so q τ), (false, so s τ), (false, so r σ)])ᴴ
      = ∑ p, ∑ q, ∑ r, ∑ s, ∑ σ : Fin 2, ∑ τ : Fin 2,
      (g p r q s : ℂ) • wordMat [(true, so p σ), (true, so q τ), (false, so s τ), (false, so r σ)] := by
    set Φ : SpIdx m → SpIdx m → SpIdx m → SpIdx m → Matrix (Cfg m) (Cfg m) ℂ := fun p q r s =>
      ∑ σ : Fin 2, ∑ τ : Fin 2,
      (g p r q s : ℂ) • wordMat [(true, so p σ), (true, so q τ), (false, so s τ), (false, so r σ)] with hΦ
    have hL : ∀ p q r s, (Φ p q r s)ᴴ = Φ r s p q := by
      intro p q r s
      simp only [hΦ, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, wordMat_adj]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      simp [adjW, hg p r q s]
    change (∑ p, ∑ q, ∑ r, ∑ s, Φ p q r s)ᴴ = ∑ p, ∑ q, ∑ r, ∑ s, Φ p q r s
    simp only [Matrix.conjTranspose_sum, hL]
    have key : ∀ F : SpIdx m → SpIdx m → SpIdx m → SpIdx m → Matrix (Cfg m) (Cfg m) ℂ,
        ∑ p, ∑ q, ∑ r, ∑ s, F p q r s = ∑ a : SpIdx m × SpIdx m, ∑ b : SpIdx m × SpIdx m, F a.1 a.2 b.1 b.2 := by
      intro F
      simp only [Fintype.sum_prod_type]
    rw [key (fun p q r s => Φ r s p q), key Φ]
    exact Finset.sum_comm
  rw [e1, e2]; simp

lemma oneE_comm (nuc : Finset R3) (f g : R3 → ℝ) : oneE nuc f g = oneE nuc g f := by
  unfold oneE
  congr 1
  · congr 2; funext x; exact real_inner_comm _ _
  · refine Finset.sum_congr rfl fun N _ => ?_
    congr 1; funext x; rw [mul_comm (f x)]

lemma twoE_comm (f g h k : R3 → ℝ) : twoE f g h k = twoE g f k h := by
  unfold twoE
  congr 1; funext x; congr 1; funext y
  ring

theorem HChain_herm (B : SBasis) (ds d : ℝ) (m : ℕ) : (HChain B ds d m).IsHermitian :=
  sqHam_herm (fun _ _ => oneE_comm _ _ _) (fun _ _ _ _ => twoE_comm _ _ _ _)

end Herm

namespace NVac

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma qf_diff_abs {H H' : Matrix Z Z ℂ} {ε : ℝ}
    (hc : ∀ v, ‖Matrix.toEuclideanLin (H - H') v‖ ≤ ε * ‖v‖) (v : EuclideanSpace ℂ Z) :
    |qf H v - qf H' v| ≤ ε * ‖v‖ ^ 2 := by
  have e : qf H v - qf H' v =
      RCLike.re (inner ℂ v (Matrix.toEuclideanLin (H - H') v)) := by
    unfold qf
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
  rw [e]
  calc _ ≤ ‖inner ℂ v (Matrix.toEuclideanLin (H - H') v)‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin (H - H') v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (ε * ‖v‖) := mul_le_mul_of_nonneg_left (hc v) (norm_nonneg _)
    _ = ε * ‖v‖ ^ 2 := by ring

theorem exists_setting_of_close [Nontrivial Z] (P0 : Setting Z) {H : Matrix Z Z ℂ}
    (hH : H.IsHermitian) {ε : ℝ}
    (hc : ∀ v, ‖Matrix.toEuclideanLin (H - P0.H) v‖ ≤ ε * ‖v‖) (hε : 2 * ε < P0.gap) :
    ∃ P : Setting Z, P.H = H := by
  set b := hH.eigenvectorBasis with hbdef
  set lam := hH.eigenvalues with hlamdef
  have hb : ∀ i, Matrix.toEuclideanLin H (b i) = (lam i : ℂ) • b i := by
    intro i
    have := hH.mulVec_eigenvectorBasis i
    ext z
    have h2 := congrFun this z
    simpa [hbdef, hlamdef, Matrix.toLpLin_apply, Complex.real_smul] using h2
  have hexp := qf_eq_expand hH b lam hb
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset Z) lam Finset.univ_nonempty
  have hmin : ∀ i, lam i0 ≤ lam i := fun i => hi0 i (Finset.mem_univ i)
  -- Rayleigh of g0
  have hg0 : lam i0 ≤ P0.E0 + ε := by
    have h1 : lam i0 * ‖P0.g‖ ^ 2 ≤ qf H P0.g := by
      rw [hexp, ← sum_sq_inner b P0.g, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
    have h2 := qf_diff_abs hc P0.g
    have h3 : qf P0.H P0.g = P0.E0 := by
      unfold qf
      rw [P0.H_g, inner_smul_right, inner_self_eq_norm_sq_to_K, P0.norm_g]; simp
    rw [P0.norm_g] at h1 h2
    rw [h3] at h2
    have := (abs_le.mp h2).2
    nlinarith
  refine ⟨⟨H, hH, i0, fun j hj => ?_⟩, rfl⟩
  show lam i0 < lam j
  by_contra hcon
  have hle : lam j = lam i0 := le_antisymm (not_lt.mp hcon) (hmin j)
  obtain ⟨a, c, hac, horth⟩ := H2Pert.exists_ortho (inner ℂ P0.g (b i0)) (inner ℂ P0.g (b j))
  set v : EuclideanSpace ℂ Z := a • b i0 + c • b j with hv
  have hov : inner ℂ P0.g v = 0 := by
    rw [hv, inner_add_right, inner_smul_right, inner_smul_right]
    exact horth
  have hHv : Matrix.toEuclideanLin H v = (lam i0 : ℂ) • v := by
    rw [hv, map_add, map_smul, map_smul, hb, hb, hle]
    module
  have hvne : 0 < ‖v‖ ^ 2 := by
    have hij : i0 ≠ j := fun e => hj e.symm
    have hn : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
      rw [hv]
      have := b.orthonormal
      have h0 : inner ℂ (a • b i0) (c • b j) = 0 := by
        rw [inner_smul_left, inner_smul_right, b.inner_eq_zero hij]; simp
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • b i0) (c • b j) h0
      rw [norm_smul, norm_smul, b.orthonormal.1 i0, b.orthonormal.1 j] at this
      nlinarith
    rw [hn]
    rcases hac with ha | hc'
    · have := norm_pos_iff.mpr ha; positivity
    · have := norm_pos_iff.mpr hc'; positivity
  have hqv : qf H v = lam i0 * ‖v‖ ^ 2 := by
    unfold qf
    rw [hHv, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have : (lam i0 : ℂ) * (‖v‖ : ℂ) ^ 2 = ((lam i0 * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    show (((lam i0 : ℂ) * (‖v‖ : ℂ) ^ 2 : ℂ)).re = _
    rw [this, Complex.ofReal_re]
  have hg := P0.gap_bound v
  rw [hov] at hg
  have h2 := (abs_le.mp (qf_diff_abs hc v)).1
  simp only [norm_zero] at hg
  have hmain : (P0.E0 + P0.gap - ε - lam i0) * ‖v‖ ^ 2 ≤ 0 := by nlinarith
  have : P0.E0 + P0.gap - ε - lam i0 ≤ 0 := by
    by_contra hh
    push Not at hh
    have := mul_pos hh hvne
    linarith
  linarith


end NVac

open ASQCI.Adapt

theorem prop2_sto3g_nonvacuous {EB EA J Dl w : ℝ} (chem : H2Chem (hIso sto3gH dsH2) EB EA J Dl w) :
    ∀ m : ℕ, 2 ≤ m → ∀ [Nontrivial (Cfg m)], ∃ D : ℝ, ∀ d ≥ D, ∀ c : ℝ,
      ∃ P : Setting (Cfg m), P.H = HChain sto3gH dsH2 d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) ∧
      ∃ (Λ : ℝ) (R : Run P (pool m) Λ (psiInit EB EA J m) m), R.C 0 = 1 ∧ GlobalOpt R ∧
      ∃ M : Shots.ShotModel (Cfg m) (Fin (m + 1)),
        (∀ (i : Fin (m + 1)) (z : Cfg m), M.P i (some z) = ‖(R.C i.val (psiInit EB EA J m)) z‖ ^ 2) ∧
        (∀ i : Fin (m + 1), M.P i none = 0) := by
  intro m hm _
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C, d0, hC, hd0, hV⟩ := V_bound sto3gH dsH2_pos m hm1
  refine ⟨max d0 (4 * C / Dl + 1), fun d hd c => ?_⟩
  have hDl := chem.Dl_pos
  have hd1 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : 4 * C / Dl + 1 ≤ d := le_trans (le_max_right _ _) hd
  have hdpos : 0 < d := lt_of_lt_of_le hd0 hd1
  obtain ⟨P0, hP0H, -, hgap, -⟩ := exists_setting_H0 (m := m) chem c
  have hCd : 2 * (C / d) < P0.gap := by
    have h1 : C / d ≤ Dl / 4 := by
      rw [div_le_iff₀ hdpos]
      have : 4 * C / Dl ≤ d - 1 := by linarith
      rw [div_le_iff₀ hDl] at this
      nlinarith
    linarith
  have hHerm : (HChain sto3gH dsH2 d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)).IsHermitian := by
    have h1 := Herm.HChain_herm sto3gH dsH2 d m
    unfold Matrix.IsHermitian at *
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1]
  obtain ⟨P, hPH⟩ := NVac.exists_setting_of_close P0 hHerm (ε := C / d)
    (fun v => by
      have : HChain sto3gH dsH2 d m + (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ) - P0.H
          = HChain sto3gH dsH2 d m - H0 (hIso sto3gH dsH2) := by
        rw [hP0H]; abel
      rw [this]; exact hV d hd1 v) hCd
  refine ⟨P, hPH, ?_⟩
  obtain ⟨R, hC0, hG⟩ := NonVac.exists_run (m := m) hm1 P EB EA J
  obtain ⟨M, hM1, hM2⟩ := NonVac.exists_shotModel R
  exact ⟨_, R, hC0, hG, M, hM1, hM2⟩

end Mol
end H2C
end ASQCI
