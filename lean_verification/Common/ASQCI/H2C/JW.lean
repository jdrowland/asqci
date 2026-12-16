import ASQCI.H2C.Model

/-!
# Jordan–Wigner words: matrix entries, powers, and pool membership

Properties of the fermionic ladder-word operators `gen w` of `H2C.Model` (`applyWord`, `wordMat`) needed to
show that the singles/doubles pool is admissible for the ADAPT analysis.
* `applyWord_sign`, `applyLadder_inj`, `applyWord_inj`: signs are `±1` and words act injectively.
* `wordMat_ne`, `wordMat_col`, `wordMat_row`, `wordMat_unit`: each row/column of `wordMat w` has at most one
  nonzero entry, of modulus 1 (`wordMat_col_unique`, `wordMat_row_unique`).
* `single_sq`, `double_sq`, `double_diag`, `mat_sq_zero`, `cube_of`: `wordMat w ^ 2 = 0` for spin-preserving
  single and double excitations (distinct indices).
* `gen_star`: `star (gen w) = -gen w` (anti-Hermitian); `gen_single_cube`, `gen_double_cube`:
  `B ^ 3 = -B`; `norm_le_one_of_cube`: `‖B‖ ≤ 1`.
* `pool_cube`, `pool_antiherm`, `pool_norm_le_one`: every `B ∈ pool m` is anti-Hermitian with
  `B ^ 3 = -B` and `‖B‖ ≤ 1`; `gen_pairWord_mem_pool`: the pair generator is in the pool.
Paper: the pool condition `‖A‖ ≤ 1`, `A† = -A` of Sec. `sec:algorithms`.
-/

open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C
namespace JW

variable {m : ℕ}

lemma applyWord_cons (o : Ladder m) (w : List (Ladder m)) (x : Occ m) :
    applyWord (o :: w) x = applyLadder o (applyWord w x) := by
  simp [applyWord]

lemma applyWord_nil (x : Occ m) : applyWord ([] : List (Ladder m)) x = some (x, 1) := by
  simp [applyWord]

/-- signs stay `±1` -/
lemma applyWord_sign (w : List (Ladder m)) (x x' : Occ m) (s : ℤ)
    (h : applyWord w x = some (x', s)) : s.natAbs = 1 := by
  induction w generalizing x' s with
  | nil => rw [applyWord_nil] at h; simp at h; rw [← h.2]; rfl
  | cons o w ih =>
    rw [applyWord_cons] at h
    cases hw : applyWord w x with
    | none => rw [hw] at h; simp [applyLadder] at h
    | some z =>
      obtain ⟨z1, z2⟩ := z
      rw [hw] at h
      simp only [applyLadder] at h
      split_ifs at h with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, Int.natAbs_mul, Int.natAbs_pow, ih z1 z2 hw]; simp

lemma applyLadder_inj (o : Ladder m) (x x'' y : Occ m) (s s'' t t' : ℤ)
    (h1 : applyLadder o (some (x, s)) = some (y, t))
    (h2 : applyLadder o (some (x'', s'')) = some (y, t')) : x = x'' := by
  simp only [applyLadder] at h1 h2
  split_ifs at h1 h2 with c1 c2
  simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨e1, -⟩ := h1
  obtain ⟨e2, -⟩ := h2
  have hx : x o.2 = !o.1 := by revert c1; cases o.1 <;> cases x o.2 <;> simp
  have hx'' : x'' o.2 = !o.1 := by revert c2; cases o.1 <;> cases x'' o.2 <;> simp
  funext z
  by_cases hz : z = o.2
  · subst hz; rw [hx, hx'']
  · have a := congrFun e1 z
    have b := congrFun e2 z
    rw [Function.update_of_ne hz] at a b
    rw [a, b]

lemma applyWord_inj (w : List (Ladder m)) (x x'' y : Occ m) (s s'' : ℤ)
    (h1 : applyWord w x = some (y, s)) (h2 : applyWord w x'' = some (y, s'')) : x = x'' := by
  induction w generalizing y s s'' with
  | nil => rw [applyWord_nil] at h1 h2; simp at h1 h2; rw [h1.1, h2.1]
  | cons o w ih =>
    rw [applyWord_cons] at h1 h2
    cases hw : applyWord w x with
    | none => rw [hw] at h1; simp [applyLadder] at h1
    | some z =>
      obtain ⟨z1, z2⟩ := z
      cases hw' : applyWord w x'' with
      | none => rw [hw'] at h2; simp [applyLadder] at h2
      | some z' =>
        obtain ⟨z1', z2'⟩ := z'
        rw [hw] at h1; rw [hw'] at h2
        have : z1 = z1' := by
          cases h1' : applyLadder o (some (z1, z2)) with
          | none => rw [h1'] at h1; simp at h1
          | some r =>
            cases h2' : applyLadder o (some (z1', z2')) with
            | none => rw [h2'] at h2; simp at h2
            | some r' =>
              rw [h1'] at h1; rw [h2'] at h2
              simp only [Option.some.injEq] at h1 h2
              obtain ⟨r1, r2⟩ := r
              obtain ⟨r1', r2'⟩ := r'
              simp only [Prod.mk.injEq] at h1 h2
              have e : r1 = r1' := by rw [h1.1, h2.1]
              subst e
              exact applyLadder_inj o z1 z1' r1 z2 z2' r2 r2' h1' h2'
        subst this
        exact ih z1 z2 z2' hw hw'


/-! ### entries of `wordMat` -/

lemma wordMat_ne (w : List (Ladder m)) (y x : Cfg m) (h : wordMat w y x ≠ 0) :
    ∃ s : ℤ, applyWord w x.1 = some (y.1, s) ∧ s.natAbs = 1 ∧ wordMat w y x = (s : ℂ) := by
  have key : ∀ z : Option (Occ m × ℤ), applyWord w x.1 = z →
      wordMat w y x = (match z with
        | some (x', s) => if x' = y.1 then (s : ℂ) else 0
        | none => 0) := by
    intro z hz; unfold wordMat; rw [hz]; rfl
  cases hw : applyWord w x.1 with
  | none => rw [key _ hw] at h; simp at h
  | some z =>
    obtain ⟨z1, z2⟩ := z
    rw [key _ hw] at h
    simp only at h
    by_cases c : z1 = y.1
    · subst c
      exact ⟨z2, rfl, applyWord_sign w x.1 _ z2 hw, by rw [key _ hw]; simp⟩
    · simp [c] at h

lemma wordMat_col (w : List (Ladder m)) (a b x : Cfg m) (ha : wordMat w a x ≠ 0)
    (hb : wordMat w b x ≠ 0) : a = b := by
  obtain ⟨s, h1, -⟩ := wordMat_ne w a x ha
  obtain ⟨t, h2, -⟩ := wordMat_ne w b x hb
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact Subtype.ext h2.1

lemma wordMat_row (w : List (Ladder m)) (a x y : Cfg m) (hx : wordMat w a x ≠ 0)
    (hy : wordMat w a y ≠ 0) : x = y := by
  obtain ⟨s, h1, -⟩ := wordMat_ne w a x hx
  obtain ⟨t, h2, -⟩ := wordMat_ne w a y hy
  exact Subtype.ext (applyWord_inj w _ _ _ _ _ h1 h2)

lemma wordMat_unit (w : List (Ladder m)) (a x : Cfg m) (h : wordMat w a x ≠ 0) :
    star (wordMat w a x) * wordMat w a x = 1 := by
  obtain ⟨s, -, hs, he⟩ := wordMat_ne w a x h
  rw [he]
  rcases Int.natAbs_eq_iff.mp hs with h | h <;> simp [h]

/-- abstract: a "monomial" matrix is a partial isometry, `M M† M = M` -/
lemma mono_mmm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hcol : ∀ a b x, M a x ≠ 0 → M b x ≠ 0 → a = b)
    (hrow : ∀ a x y, M a x ≠ 0 → M a y ≠ 0 → x = y)
    (hunit : ∀ a x, M a x ≠ 0 → star (M a x) * M a x = 1) :
    M * Mᴴ * M = M := by
  ext a b
  rw [Matrix.mul_apply]
  have inner : ∀ d, (M * Mᴴ) a d = if a = d then (∑ c, M a c * star (M a c)) else 0 := by
    intro d
    rw [Matrix.mul_apply]
    split_ifs with had
    · subst had; simp [Matrix.conjTranspose_apply]
    · apply Finset.sum_eq_zero
      intro c _
      by_cases h1 : M a c = 0
      · simp [h1]
      · by_cases h2 : M d c = 0
        · simp [Matrix.conjTranspose_apply, h2]
        · exact absurd (hcol a d c h1 h2) had
  simp_rw [inner]
  rw [Finset.sum_eq_single a (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp only [ite_true]
  by_cases hab : M a b = 0
  · simp [hab]
  · have : ∑ c, M a c * star (M a c) = 1 := by
      rw [Finset.sum_eq_single b (fun c _ hc => by
        by_cases h : M a c = 0
        · simp [h]
        · exact absurd (hrow a c b h hab) hc) (by simp)]
      rw [mul_comm]; exact hunit a b hab
    rw [this, one_mul]

lemma cube_of {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h1 : M * M = 0) (h3 : M * Mᴴ * M = M) :
    (M - Mᴴ) * ((M - Mᴴ) * (M - Mᴴ)) = -(M - Mᴴ) := by
  have h2 : Mᴴ * Mᴴ = 0 := by rw [← Matrix.conjTranspose_mul, h1]; simp
  have h4 : Mᴴ * M * Mᴴ = Mᴴ := by
    have := congrArg Matrix.conjTranspose h3
    simpa [Matrix.conjTranspose_mul, mul_assoc] using this
  have t1 : M * (M * M) = 0 := by rw [h1]; simp
  have t2 : M * (M * Mᴴ) = 0 := by rw [← mul_assoc, h1]; simp
  have t3 : M * (Mᴴ * M) = M := by rw [← mul_assoc]; exact h3
  have t4 : M * (Mᴴ * Mᴴ) = 0 := by rw [h2]; simp
  have t5 : Mᴴ * (M * M) = 0 := by rw [h1]; simp
  have t6 : Mᴴ * (M * Mᴴ) = Mᴴ := by rw [← mul_assoc]; exact h4
  have t7 : Mᴴ * (Mᴴ * M) = 0 := by rw [← mul_assoc, h2]; simp
  have t8 : Mᴴ * (Mᴴ * Mᴴ) = 0 := by rw [h2]; simp
  simp only [sub_mul, mul_sub, t1, t2, t3, t4, t5, t6, t7, t8]
  abel


/-! ### two-step "applied twice is zero" criterion -/

lemma mat_sq_zero (w : List (Ladder m))
    (h : ∀ x y : Occ m, ∀ s : ℤ, applyWord w x = some (y, s) → applyWord w y = none) :
    wordMat w * wordMat w = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases h1 : wordMat w a c = 0
  · simp [h1]
  · by_cases h2 : wordMat w c b = 0
    · simp [h2]
    · exfalso
      obtain ⟨s, hs, -⟩ := wordMat_ne w c b h2
      obtain ⟨t, ht, -⟩ := wordMat_ne w a c h1
      have := h _ _ _ hs
      rw [this] at ht
      simp at ht

lemma single_eval {p q : SO m} (hpq : p ≠ q) (x : Occ m) :
    applyWord (singleWord p q) x = 
      if x q = true ∧ x p = false then
        some (Function.update (Function.update x q false) p true,
          (1 * (-1) ^ below x q) * (-1) ^ below (Function.update x q false) p)
      else none := by
  simp only [singleWord, applyWord, List.foldr, applyLadder]
  by_cases h1 : x q = true
  · by_cases h2 : x p = false
    · simp [h1, h2, Function.update_of_ne hpq]
    · have : x p = true := by simpa using h2
      simp [h1, this, Function.update_of_ne hpq]
  · have : x q = false := by simpa using h1
    simp [this]


lemma single_some {p q : SO m} (hpq : p ≠ q) {x y : Occ m} {t : ℤ}
    (h : applyWord (singleWord p q) x = some (y, t)) :
    x q = true ∧ x p = false ∧ y = Function.update (Function.update x q false) p true := by
  rw [single_eval hpq] at h
  split_ifs at h with c
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨c.1, c.2, h.1.symm⟩

lemma single_sq (p q : SO m) (hpq : p ≠ q) :
    wordMat (singleWord p q) * wordMat (singleWord p q) = 0 := by
  apply mat_sq_zero
  intro x y t h
  obtain ⟨-, -, rfl⟩ := single_some hpq h
  rw [single_eval hpq]
  rw [ite_eq_right]
  simp [Function.update_of_ne hpq.symm]

lemma double_some {p q r s : SO m} {x y : Occ m} {t : ℤ}
    (h : applyWord (doubleWord p q r s) x = some (y, t)) :
    x s = true ∧ (Function.update x s false) r = true ∧
      (Function.update (Function.update x s false) r false) q = false ∧
      (Function.update (Function.update (Function.update x s false) r false) q true) p = false ∧
      y = Function.update (Function.update (Function.update (Function.update x s false) r false) q true) p true := by
  simp only [doubleWord, applyWord, List.foldr, applyLadder] at h
  by_cases c1 : x s = true
  · by_cases c2 : (Function.update x s false) r = true
    · by_cases c3 : (Function.update (Function.update x s false) r false) q = false
      · by_cases c4 : (Function.update (Function.update (Function.update x s false) r false) q true) p = false
        · simp [c1, c2, c3, c4] at h
          exact ⟨c1,c2,c3,c4,h.1.symm⟩
        · exfalso
          simp at c4
          simp [c1, c2, c3, c4] at h
      · exfalso
        simp at c3
        simp [c1, c2, c3] at h
    · exfalso
      simp at c2
      simp [c1, c2] at h
  · exfalso
    simp at c1
    simp [c1] at h


lemma double_sq {p q r s : SO m} (hpq : p ≠ q) (hrs : r ≠ s)
    (hnd : ¬ ((r = p ∧ s = q) ∨ (r = q ∧ s = p))) :
    wordMat (doubleWord p q r s) * wordMat (doubleWord p q r s) = 0 := by
  apply mat_sq_zero
  intro x y t h
  obtain ⟨-, -, -, -, hy⟩ := double_some h
  cases h2 : applyWord (doubleWord p q r s) y with
  | none => rfl
  | some z =>
    obtain ⟨z1, z2⟩ := z
    exfalso
    obtain ⟨d1, d2, -, -, -⟩ := double_some h2
    have key : ∀ z, (z = r ∨ z = s) → y z = true → z = p ∨ z = q := by
      intro z hz hyz
      by_contra hc
      push Not at hc
      rw [hy] at hyz
      rcases hz with rfl | rfl <;> simp [Function.update_apply, hc.1, hc.2] at hyz
    have hs := key s (Or.inr rfl) d1
    have hr := key r (Or.inl rfl) (by
      simpa [Function.update_apply, hrs] using d2)
    rcases hs with hs | hs <;> rcases hr with hr | hr <;> simp_all

lemma double_diag {p q r s : SO m} (hpq : p ≠ q) (hrs : r ≠ s)
    (hd : (r = p ∧ s = q) ∨ (r = q ∧ s = p)) {x y : Occ m} {t : ℤ}
    (h : applyWord (doubleWord p q r s) x = some (y, t)) : y = x := by
  obtain ⟨c1, c2, -, -, hy⟩ := double_some h
  rw [hy]
  have c2' : x r = true := by simpa [Function.update_apply, hrs] using c2
  funext z
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hzp : z = r
    · subst hzp; simp [c2']
    · by_cases hzq : z = s
      · subst hzq; simp [Function.update_apply, c1]
      · simp [hzp, hzq]
  · by_cases hzp : z = s
    · subst hzp; simp [c1]
    · by_cases hzq : z = r
      · subst hzq; simp [Function.update_apply, c2']
      · simp [hzp, hzq]


/-! ### diagonal words, generators, norms -/

lemma mat_herm_of_diag (w : List (Ladder m))
    (h : ∀ x y : Occ m, ∀ t : ℤ, applyWord w x = some (y, t) → y = x) :
    wordMat w = (wordMat w)ᴴ := by
  have hz : ∀ y x : Cfg m, y ≠ x → wordMat w y x = 0 := by
    intro y x hyx
    by_contra hne
    obtain ⟨t, ht, -⟩ := wordMat_ne w y x hne
    exact hyx (Subtype.ext (h _ _ _ ht))
  ext y x
  rw [Matrix.conjTranspose_apply]
  by_cases hyx : y = x
  · subst hyx
    by_cases h0 : wordMat w y y = 0
    · simp [h0]
    · obtain ⟨t, -, -, ht⟩ := wordMat_ne w y y h0
      rw [ht]; simp
  · rw [hz y x hyx, hz x y (Ne.symm hyx)]; simp

lemma gen_star (w : List (Ladder m)) : star (gen w) = -gen w := by
  unfold gen
  rw [← map_star, ← map_neg, Matrix.star_eq_conjTranspose]
  congr 1
  simp [Matrix.conjTranspose_sub]

lemma gen_eq_zero_of_herm (w : List (Ladder m)) (h : wordMat w = (wordMat w)ᴴ) : gen w = 0 := by
  unfold gen; rw [← h]; simp

lemma gen_cube_of (w : List (Ladder m)) (h1 : wordMat w * wordMat w = 0) :
    gen w ^ 3 = -gen w := by
  have h3 := cube_of (wordMat w) h1
    (mono_mmm _ (wordMat_col w) (wordMat_row w) (wordMat_unit w))
  unfold gen
  rw [pow_three, ← map_mul, ← map_mul, ← map_neg, h3]

lemma gen_cube_of_zero (w : List (Ladder m)) (h : gen w = 0) : gen w ^ 3 = -gen w := by
  rw [h]; simp

lemma norm_le_one_of_cube {Z : Type*} [Fintype Z] [DecidableEq Z] (A : Op Z)
    (hs : star A = -A) (hc : A ^ 3 = -A) : ‖A‖ ≤ 1 := by
  have hP : star (star A * A) = star A * A := by simp
  have hPe : star A * A = -(A * A) := by rw [hs]; exact neg_mul A A
  have hPP : (star A * A) * (star A * A) = star A * A := by
    rw [hPe, neg_mul_neg (A * A) (A * A)]
    calc (A * A) * (A * A) = A * (A * (A * A)) := by rw [mul_assoc]
      _ = A * A ^ 3 := by rw [pow_three]
      _ = -(A * A) := by rw [hc]; exact mul_neg A A
  have h1 : ‖star A * A‖ * ‖star A * A‖ = ‖star A * A‖ := by
    have := CStarRing.norm_star_mul_self (x := star A * A)
    rw [hP, hPP] at this
    exact this.symm
  have h2 : ‖star A * A‖ ≤ 1 := by
    have := norm_nonneg (star A * A)
    nlinarith
  have h3 : ‖A‖ * ‖A‖ = ‖star A * A‖ := (CStarRing.norm_star_mul_self (x := A)).symm
  nlinarith [norm_nonneg A]

lemma gen_single_cube {p q : SO m} (h : IsSingle p q) : gen (singleWord p q) ^ 3 = -gen (singleWord p q) :=
  gen_cube_of _ (single_sq p q h.1)

lemma gen_double_cube {p q r s : SO m} (h : IsDouble p q r s) :
    gen (doubleWord p q r s) ^ 3 = -gen (doubleWord p q r s) := by
  by_cases hd : (r = p ∧ s = q) ∨ (r = q ∧ s = p)
  · apply gen_cube_of_zero
    apply gen_eq_zero_of_herm
    exact mat_herm_of_diag _ (fun x y t ht => double_diag h.1 h.2.1 hd ht)
  · exact gen_cube_of _ (double_sq h.1 h.2.1 hd)

end JW

open JW

/-- every entry of `wordMat w` is `0` or `±1` -/
theorem wordMat_entry (w : List (Ladder m)) (y x : Cfg m) :
    wordMat w y x = 0 ∨ wordMat w y x = 1 ∨ wordMat w y x = -1 := by
  by_cases h : wordMat w y x = 0
  · exact Or.inl h
  · obtain ⟨s, -, hs, he⟩ := wordMat_ne w y x h
    rcases Int.natAbs_eq_iff.mp hs with h | h <;> simp [he, h]

theorem wordMat_col_unique (w : List (Ladder m)) (a b x : Cfg m) (ha : wordMat w a x ≠ 0)
    (hb : wordMat w b x ≠ 0) : a = b := JW.wordMat_col w a b x ha hb

theorem wordMat_row_unique (w : List (Ladder m)) (a x y : Cfg m) (hx : wordMat w a x ≠ 0)
    (hy : wordMat w a y ≠ 0) : x = y := JW.wordMat_row w a x y hx hy

theorem gen_star_neg (w : List (Ladder m)) : star (gen w) = -gen w := JW.gen_star w

theorem gen_single_cube' {p q : SO m} (h : IsSingle p q) :
    gen (singleWord p q) ^ 3 = -gen (singleWord p q) := JW.gen_single_cube h

theorem gen_double_cube' {p q r s : SO m} (h : IsDouble p q r s) :
    gen (doubleWord p q r s) ^ 3 = -gen (doubleWord p q r s) := JW.gen_double_cube h

theorem gen_single_norm_le {p q : SO m} (h : IsSingle p q) : ‖gen (singleWord p q)‖ ≤ 1 :=
  norm_le_one_of_cube _ (gen_star _) (gen_single_cube h)

theorem gen_double_norm_le {p q r s : SO m} (h : IsDouble p q r s) :
    ‖gen (doubleWord p q r s)‖ ≤ 1 :=
  norm_le_one_of_cube _ (gen_star _) (gen_double_cube h)

/-- every pool element is a generator of a single or a double word -/
theorem mem_pool_cases {B : Op (Cfg m)} (hB : B ∈ pool m) :
    (∃ p q, IsSingle p q ∧ B = gen (singleWord p q)) ∨
    (∃ p q r s, IsDouble p q r s ∧ B = gen (doubleWord p q r s)) := by
  classical
  unfold pool at hB
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hB
  rcases hB with ⟨pq, hpq, rfl⟩ | ⟨t, ht, rfl⟩
  · exact Or.inl ⟨pq.1, pq.2, (Finset.mem_filter.mp hpq).2, rfl⟩
  · exact Or.inr ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, (Finset.mem_filter.mp ht).2, rfl⟩

/-- every pool element satisfies `B^3 = -B` -/
theorem pool_cube {B : Op (Cfg m)} (hB : B ∈ pool m) : B ^ 3 = -B := by
  rcases mem_pool_cases hB with ⟨p, q, h, rfl⟩ | ⟨p, q, r, s, h, rfl⟩
  · exact gen_single_cube' h
  · exact gen_double_cube' h

/-- **pool elements are anti-Hermitian contractions** -/
theorem pool_antiherm {B : Op (Cfg m)} (hB : B ∈ pool m) : star B = -B ∧ ‖B‖ ≤ 1 := by
  rcases mem_pool_cases hB with ⟨p, q, h, rfl⟩ | ⟨p, q, r, s, h, rfl⟩
  · exact ⟨gen_star_neg _, gen_single_norm_le h⟩
  · exact ⟨gen_star_neg _, gen_double_norm_le h⟩

theorem pool_norm_le_one {B : Op (Cfg m)} (hB : B ∈ pool m) : ‖B‖ ≤ 1 := (pool_antiherm hB).2

/-- the local pair-transfer generator is in the pool -/
theorem gen_pairWord_mem_pool (r : Fin m) : gen (pairWord r) ∈ pool m := by
  classical
  unfold pool
  rw [Finset.mem_union]
  right
  rw [Finset.mem_image]
  refine ⟨((r, (1, 0)), (r, (1, 1)), (r, (0, 1)), (r, (0, 0))), ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp [IsDouble, spin]

end H2C
end ASQCI
