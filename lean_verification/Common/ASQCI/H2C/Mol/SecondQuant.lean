import ASQCI.H2C.Mol.Model

/-!
# Second quantization bounds: `‖wordMat w‖ ≤ 1` and the `sqHam` coefficient-perturbation bound
-/

open Finset Matrix

namespace ASQCI
namespace H2C
namespace Mol

namespace SecondQuant

theorem ladder_inj {m : ℕ} (o : Ladder m) {x1 x2 x' : Occ m} {s1 s2 t1 t2 : ℤ}
    (h1 : applyLadder o (some (x1, s1)) = some (x', t1))
    (h2 : applyLadder o (some (x2, s2)) = some (x', t2)) : x1 = x2 := by
  unfold applyLadder at h1 h2
  dsimp only at h1 h2
  split_ifs at h1 h2 with c1 c2
  simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨e1, _⟩ := h1
  obtain ⟨e2, _⟩ := h2
  funext p
  by_cases hp : p = o.2
  · subst hp
    have a1 : x1 o.2 = !o.1 := by revert c1; cases o.1 <;> cases x1 o.2 <;> simp
    have a2 : x2 o.2 = !o.1 := by revert c2; cases o.1 <;> cases x2 o.2 <;> simp
    rw [a1, a2]
  · have a1 : x1 p = x' p := by rw [← e1]; simp [hp]
    have a2 : x2 p = x' p := by rw [← e2]; simp [hp]
    rw [a1, a2]

theorem fold_inj {m : ℕ} (w : List (Ladder m)) :
    ∀ {x1 x2 x' : Occ m} {s1 s2 t1 t2 : ℤ},
    w.foldr applyLadder (some (x1, s1)) = some (x', t1) →
    w.foldr applyLadder (some (x2, s2)) = some (x', t2) → x1 = x2 := by
  induction w with
  | nil =>
    intro x1 x2 x' s1 s2 t1 t2 h1 h2
    simp only [List.foldr_nil, Option.some.injEq, Prod.mk.injEq] at h1 h2
    rw [h1.1, h2.1]
  | cons o w ih =>
    intro x1 x2 x' s1 s2 t1 t2 h1 h2
    simp only [List.foldr_cons] at h1 h2
    revert h1 h2
    cases ha : w.foldr applyLadder (some (x1, s1)) with
    | none => simp [applyLadder]
    | some a =>
      cases hb : w.foldr applyLadder (some (x2, s2)) with
      | none => simp [applyLadder]
      | some b =>
        intro h1 h2
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        have := ladder_inj o h1 h2
        subst this
        exact ih ha hb

theorem ladder_sign {m : ℕ} (o : Ladder m) {x x' : Occ m} {s t : ℤ}
    (h : applyLadder o (some (x, s)) = some (x', t)) : t.natAbs = s.natAbs := by
  unfold applyLadder at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  simp [Int.natAbs_mul, Int.natAbs_pow]

theorem fold_sign {m : ℕ} (w : List (Ladder m)) :
    ∀ {x x' : Occ m} {s t : ℤ},
    w.foldr applyLadder (some (x, s)) = some (x', t) → t.natAbs = s.natAbs := by
  induction w with
  | nil =>
    intro x x' s t h
    simp only [List.foldr_nil, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | cons o w ih =>
    intro x x' s t h
    simp only [List.foldr_cons] at h
    revert h
    cases ha : w.foldr applyLadder (some (x, s)) with
    | none => simp [applyLadder]
    | some a =>
      obtain ⟨a1, a2⟩ := a
      intro h
      rw [ladder_sign o h]
      exact ih ha

theorem wordMat_entry_le {m : ℕ} (w : List (Ladder m)) (y x : Cfg m) : ‖wordMat w y x‖ ≤ 1 := by
  unfold wordMat
  cases h : applyWord w x.1 with
  | none => simp
  | some p =>
    obtain ⟨x', s⟩ := p
    have hs := fold_sign w (s := 1) (by simpa [applyWord] using h)
    simp only
    split_ifs
    · have : s.natAbs = 1 := by simpa using hs
      rcases Int.natAbs_eq_iff.mp this with h | h <;> simp [h]
    · simp

theorem wordMat_row {m : ℕ} (w : List (Ladder m)) {y x1 x2 : Cfg m}
    (h1 : wordMat w y x1 ≠ 0) (h2 : wordMat w y x2 ≠ 0) : x1 = x2 := by
  unfold wordMat at h1 h2
  cases a : applyWord w x1.1 with
  | none => simp [a] at h1
  | some p =>
    cases b : applyWord w x2.1 with
    | none => simp [b] at h2
    | some q =>
      obtain ⟨x', s⟩ := p
      obtain ⟨z', t⟩ := q
      simp only [a, b] at h1 h2
      have e1 : x' = y.1 := by by_contra hc; simp [hc] at h1
      have e2 : z' = y.1 := by by_contra hc; simp [hc] at h2
      subst e1
      subst e2
      exact Subtype.ext (fold_inj w (by simpa [applyWord] using a) (by simpa [applyWord] using b))

theorem wordMat_col {m : ℕ} (w : List (Ladder m)) {y1 y2 x : Cfg m}
    (h1 : wordMat w y1 x ≠ 0) (h2 : wordMat w y2 x ≠ 0) : y1 = y2 := by
  unfold wordMat at h1 h2
  cases a : applyWord w x.1 with
  | none => simp [a] at h1
  | some p =>
    obtain ⟨x', s⟩ := p
    simp only [a] at h1 h2
    have e1 : x' = y1.1 := by by_contra hc; simp [hc] at h1
    have e2 : x' = y2.1 := by by_contra hc; simp [hc] at h2
    exact Subtype.ext (e1.symm.trans e2)

/-- generic: a matrix with entries of norm ≤ 1, ≤ 1 nonzero per row and per column, has operator norm ≤ 1 -/
theorem norm_le_of_sparse {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hle : ∀ y x, ‖M y x‖ ≤ 1)
    (hrow : ∀ y x1 x2, M y x1 ≠ 0 → M y x2 ≠ 0 → x1 = x2)
    (hcol : ∀ y1 y2 x, M y1 x ≠ 0 → M y2 x ≠ 0 → y1 = y2)
    (v : EuclideanSpace ℂ ι) : ‖Matrix.toEuclideanLin M v‖ ≤ ‖v‖ := by
  have key : ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hy : ∀ y, ‖(Matrix.toEuclideanLin M v) y‖ ^ 2 ≤ ∑ x, ‖M y x‖ * ‖v x‖ ^ 2 := by
      intro y
      have : (Matrix.toEuclideanLin M v) y = ∑ x, M y x * v x := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [this]
      by_cases hz : ∀ x, M y x = 0
      · simp [hz]
      · push Not at hz
        obtain ⟨x0, hx0⟩ := hz
        rw [Finset.sum_eq_single x0]
        · rw [norm_mul, mul_pow]
          have : ‖M y x0‖ ^ 2 ≤ ‖M y x0‖ := by
            have := hle y x0; have := norm_nonneg (M y x0); nlinarith
          calc ‖M y x0‖ ^ 2 * ‖v x0‖ ^ 2 ≤ ‖M y x0‖ * ‖v x0‖ ^ 2 := by gcongr
            _ ≤ ∑ x, ‖M y x‖ * ‖v x‖ ^ 2 :=
              Finset.single_le_sum (f := fun x => ‖M y x‖ * ‖v x‖ ^ 2)
                (fun i _ => by positivity) (Finset.mem_univ x0)
        · intro b _ hb
          have : M y b = 0 := by by_contra hc; exact hb (hrow y b x0 hc hx0)
          simp [this]
        · simp
    calc ∑ y, ‖(Matrix.toEuclideanLin M v) y‖ ^ 2 ≤ ∑ y, ∑ x, ‖M y x‖ * ‖v x‖ ^ 2 :=
          Finset.sum_le_sum (fun y _ => hy y)
      _ = ∑ x, (∑ y, ‖M y x‖) * ‖v x‖ ^ 2 := by
          rw [Finset.sum_comm]; simp [Finset.sum_mul]
      _ ≤ ∑ x, 1 * ‖v x‖ ^ 2 := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          have hc : ∑ y, ‖M y x‖ ≤ 1 := by
            by_cases hz : ∀ y, M y x = 0
            · simp [hz]
            · push Not at hz
              obtain ⟨y0, hy0⟩ := hz
              rw [Finset.sum_eq_single y0]
              · exact hle y0 x
              · intro b _ hb
                have : M b x = 0 := by by_contra hc; exact hb (hcol b y0 x hc hy0)
                simp [this]
              · simp
          gcongr
      _ = ∑ x, ‖v x‖ ^ 2 := by simp
  exact le_of_sq_le_sq (by simpa using key) (norm_nonneg _) |>.trans_eq' rfl |> fun h => by
    nlinarith [norm_nonneg (Matrix.toEuclideanLin M v), norm_nonneg v]

/-- **every ladder word has operator norm ≤ 1** on the sector -/
theorem wordMat_norm_le {m : ℕ} (w : List (Ladder m)) (v : EuclideanSpace ℂ (Cfg m)) :
    ‖Matrix.toEuclideanLin (wordMat w) v‖ ≤ ‖v‖ :=
  norm_le_of_sparse _ (wordMat_entry_le w) (fun _ _ _ => wordMat_row w) (fun _ _ _ => wordMat_col w) v


/-- operator-norm bound `‖M‖ ≤ c` on `ℂ^ι` (Euclidean norm) -/
def Bd {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ v : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin M v‖ ≤ c * ‖v‖

theorem Bd.smul {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} {M : Matrix ι ι ℂ} (h : Bd c M) (a : ℂ) :
    Bd (‖a‖ * c) (a • M) := by
  intro v
  rw [map_smul, LinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)

theorem Bd.add {ι : Type*} [Fintype ι] [DecidableEq ι] {c d : ℝ} {M N : Matrix ι ι ℂ}
    (hM : Bd c M) (hN : Bd d N) : Bd (c + d) (M + N) := by
  intro v
  rw [map_add, LinearMap.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hM v) (hN v))

theorem Bd.sum {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} (s : Finset κ) {c : κ → ℝ}
    {M : κ → Matrix ι ι ℂ} (h : ∀ i ∈ s, Bd (c i) (M i)) : Bd (∑ i ∈ s, c i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro v; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bd_wordMat {m : ℕ} (w : List (Ladder m)) : Bd 1 (wordMat w) := by
  intro v; simpa using wordMat_norm_le w v

/-- **second-quantized perturbation bound**: the `h`/`g` coefficient differences control the operator norm,
with spin multiplicities `2` (one-body) and `4 · ½ = 2` (two-body). -/
theorem sqHam_sub_norm_le {m : ℕ} (h h' : SpIdx m → SpIdx m → ℝ)
    (g g' : SpIdx m → SpIdx m → SpIdx m → SpIdx m → ℝ) (v : EuclideanSpace ℂ (Cfg m)) :
    ‖Matrix.toEuclideanLin (sqHam h g - sqHam h' g') v‖ ≤
      (2 * ∑ p, ∑ q, |h p q - h' p q| + 2 * ∑ p, ∑ q, ∑ r, ∑ s, |g p q r s - g' p q r s|) * ‖v‖ := by
  have eq : sqHam h g - sqHam h' g' =
      (∑ p, ∑ q, ∑ σ : Fin 2, ((h p q - h' p q : ℝ) : ℂ) • wordMat [(true, so p σ), (false, so q σ)]) +
      (1 / 2 : ℂ) • ∑ p, ∑ q, ∑ r, ∑ s, ∑ σ : Fin 2, ∑ τ : Fin 2,
        ((g p r q s - g' p r q s : ℝ) : ℂ) •
          wordMat [(true, so p σ), (true, so q τ), (false, so s τ), (false, so r σ)] := by
    unfold sqHam
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [eq]
  have b1 : Bd (∑ p, ∑ q, ∑ σ : Fin 2, ‖((h p q - h' p q : ℝ) : ℂ)‖ * 1)
      (∑ p, ∑ q, ∑ σ : Fin 2, ((h p q - h' p q : ℝ) : ℂ) • wordMat [(true, so p σ), (false, so q σ)]) :=
    Bd.sum _ fun p _ => Bd.sum _ fun q _ => Bd.sum _ fun σ _ => (bd_wordMat _).smul _
  have b2 : Bd (∑ p, ∑ q, ∑ r, ∑ s, ∑ σ : Fin 2, ∑ τ : Fin 2, ‖((g p r q s - g' p r q s : ℝ) : ℂ)‖ * 1)
      (∑ p, ∑ q, ∑ r, ∑ s, ∑ σ : Fin 2, ∑ τ : Fin 2, ((g p r q s - g' p r q s : ℝ) : ℂ) •
          wordMat [(true, so p σ), (true, so q τ), (false, so s τ), (false, so r σ)]) :=
    Bd.sum _ fun p _ => Bd.sum _ fun q _ => Bd.sum _ fun r _ => Bd.sum _ fun s _ =>
      Bd.sum _ fun σ _ => Bd.sum _ fun τ _ => (bd_wordMat _).smul _
  have b := b1.add (b2.smul (1 / 2 : ℂ))
  have hc : (∑ p, ∑ q, ∑ σ : Fin 2, ‖((h p q - h' p q : ℝ) : ℂ)‖ * 1) +
      ‖(1 / 2 : ℂ)‖ * (∑ p, ∑ q, ∑ r, ∑ s, ∑ σ : Fin 2, ∑ τ : Fin 2, ‖((g p r q s - g' p r q s : ℝ) : ℂ)‖ * 1) =
      2 * ∑ p, ∑ q, |h p q - h' p q| + 2 * ∑ p, ∑ q, ∑ r, ∑ s, |g p q r s - g' p q r s| := by
    have e1 : ∑ p, ∑ q, ∑ r, ∑ s, |g p r q s - g' p r q s| = ∑ p, ∑ q, ∑ r, ∑ s, |g p q r s - g' p q r s| :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    simp only [Complex.norm_real, Real.norm_eq_abs, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    rw [e1]
    norm_num
    ring
  rw [hc] at b
  exact b v

end SecondQuant
end Mol
end H2C
end ASQCI
