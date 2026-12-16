import ASQCI.H2C.Mol.Model
import ASQCI.H2C.JW

/-!
# Isolated molecules embedded in the chain

Lifts local (single-molecule) ladder words to molecule `r` of the chain (Jordan–Wigner signs from the preceding
molecules cancel for even words), and shows that the sum of isolated-molecule Hamiltonians is the second-quantized
Hamiltonian `sqHam` with block-diagonal coefficients `hBlk`, `gBlk` (`H0_hIso_eq_sqHam`).
-/

open Finset

namespace ASQCI
namespace H2C
namespace Mol
namespace Blocks

variable {m : ℕ}

def liftL (r : Fin m) (o : Ladder 1) : Ladder m := (o.1, (r, o.2.2))
def repl (x : Occ m) (r : Fin m) (xl : Occ 1) : Occ m := fun p => if p.1 = r then xl (0, p.2) else x p
def loc (x : Occ m) (r : Fin m) : Occ 1 := fun p => x (r, p.2)
def E (x : Occ m) (r : Fin m) : ℕ := (univ.filter (fun q : SO m => q.1 < r ∧ x q = true)).card

lemma loc_repl (x : Occ m) (r : Fin m) (xl : Occ 1) : loc (repl x r xl) r = xl := by
  funext p; simp only [loc, repl, ite_true]; congr; exact Subsingleton.elim _ _

lemma E_repl (x : Occ m) (r : Fin m) (xl : Occ 1) : E (repl x r xl) r = E x r := by
  unfold E; apply congrArg Finset.card; ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [repl]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rwa [ite_eq_right (ne_of_lt h1)] at h2
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rwa [ite_eq_right (ne_of_lt h1)]

lemma below_split (x : Occ m) (r : Fin m) (o : Orb) :
    below x (r, o) = E x r + below (loc x r) (0, o) := by
  unfold below E
  have hdisj : Disjoint (univ.filter (fun q : SO m => q.1 < r ∧ x q = true))
      ((univ.filter (fun p : SO 1 => rank p < rank ((0 : Fin 1), o) ∧ loc x r p = true)).image
        (fun p : SO 1 => ((r, p.2) : SO m))) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hq hq'
    obtain ⟨p, _, rfl⟩ := hq'
    exact lt_irrefl _ hq.1
  have hset : (univ.filter (fun q : SO m => rank q < rank (r, o) ∧ x q = true)) =
      (univ.filter (fun q : SO m => q.1 < r ∧ x q = true)) ∪
      ((univ.filter (fun p : SO 1 => rank p < rank ((0 : Fin 1), o) ∧ loc x r p = true)).image
        (fun p : SO 1 => ((r, p.2) : SO m))) := by
    ext ⟨q1, q2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    simp only [rank, loc]
    have h1 := q2.1.isLt; have h2 := q2.2.isLt; have h3 := o.1.isLt; have h4 := o.2.isLt
    constructor
    · rintro ⟨h, hx⟩
      by_cases hq : q1 < r
      · exact Or.inl ⟨hq, hx⟩
      · right
        have : q1 = r := by
          apply Fin.ext; have := q1.isLt; have := r.isLt
          rw [Fin.lt_def] at hq; omega
        subst this
        refine ⟨(0, q2), ⟨?_, hx⟩, rfl⟩
        simp only [Fin.val_zero]; omega
    · rintro (⟨hq, hx⟩ | ⟨p, ⟨hb, hx⟩, he⟩)
      · refine ⟨?_, hx⟩; rw [Fin.lt_def] at hq; omega
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have h5 := p.2.1.isLt; have h6 := p.2.2.isLt
        refine ⟨?_, hx⟩; simp only [Fin.val_zero] at hb; omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective]
  intro a b h
  simp only [Prod.mk.injEq, true_and] at h
  exact Prod.ext (Subsingleton.elim _ _) h

lemma repl_loc (x : Occ m) (r : Fin m) : repl x r (loc x r) = x := by
  funext p; simp only [repl, loc]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma repl_update (x : Occ m) (r : Fin m) (xl : Occ 1) (p : Fin 2 × Fin 2) (b : Bool) :
    Function.update (repl x r xl) (r, p) b = repl x r (Function.update xl (0, p) b) := by
  funext ⟨q1, q2⟩
  by_cases h : q1 = r
  · subst h
    by_cases h2 : q2 = p
    · subst h2; simp [repl]
    · simp [repl, Function.update, h2]
  · simp [repl, Function.update, h]

lemma applyWord_lift (r : Fin m) (w : List (Ladder 1)) (x : Occ m) :
    applyWord (w.map (liftL r)) x = (applyWord w (loc x r)).map
      (fun p => (repl x r p.1, p.2 * (-1) ^ (w.length * E x r))) := by
  induction w with
  | nil => simp [JW.applyWord_nil, repl_loc]
  | cons o w ih =>
    rw [List.map_cons, JW.applyWord_cons, ih, JW.applyWord_cons]
    obtain ⟨b, ⟨i, p⟩⟩ := o
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases hw : applyWord w (loc x r) with
    | none => simp [applyLadder]
    | some z =>
      obtain ⟨xl, s⟩ := z
      simp only [Option.map_some, applyLadder, liftL]
      have e1 : repl x r xl (r, p) = xl (0, p) := by simp [repl]
      simp only [e1]
      by_cases hc : (xl (0, p) = true) = b
      · simp [hc]
      · simp only [hc, ite_false, Option.map_some]
        rw [below_split, loc_repl, E_repl, repl_update]
        congr 1
        simp only [List.length_cons]
        rw [add_mul, one_mul, pow_add]
        ring_nf

/-- a local even word, lifted to molecule `r`, is the local operator `locM r` of its local matrix -/
lemma wordMat_lift (r : Fin m) (w : List (Ladder 1)) (hw : Even w.length) :
    wordMat (w.map (liftL r)) = locM r (locWordMat w) := by
  funext y x
  have hs : ((-1 : ℤ)) ^ (w.length * E x.1 r) = 1 := by
    obtain ⟨k, hk⟩ := hw
    rw [hk, ← two_mul, mul_assoc, pow_mul]; simp
  unfold wordMat locM locWordMat
  rw [applyWord_lift]
  have hl : loc x.1 r = (fun p : SO 1 => locOcc x.1 r p.2) := rfl
  rw [hl]
  cases hx : applyWord w (fun p : SO 1 => locOcc x.1 r p.2) with
  | none =>
    simp only [Option.map_none]
    split_ifs <;> rfl
  | some z =>
    obtain ⟨xl, s⟩ := z
    simp only [Option.map_some, hs, mul_one]
    by_cases h1 : repl x.1 r xl = y.1
    · have h2 : ∀ r', r' ≠ r → locOcc y.1 r' = locOcc x.1 r' := by
        intro r' hr'; funext o
        have := congrFun h1 (r', o); simp only [repl, ite_eq_right hr'] at this
        simp only [locOcc]; rw [← this]
      have h3 : (fun o : Orb => xl (0, o)) = locOcc y.1 r := by
        funext o
        have := congrFun h1 (r, o); simp only [repl, ite_true] at this; simp only [locOcc]; rw [← this]
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    · by_cases h2 : ∀ r', r' ≠ r → locOcc y.1 r' = locOcc x.1 r'
      · have h3 : (fun o : Orb => xl (0, o)) ≠ locOcc y.1 r := by
          intro h3; apply h1; funext ⟨q1, q2⟩
          by_cases hq : q1 = r
          · subst hq; simp only [repl, ite_true]; exact congrFun h3 q2
          · simp only [repl, ite_eq_right hq]; exact (congrFun (h2 q1 hq) q2).symm
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
      · rw [ite_eq_right h1, ite_eq_right h2]

lemma locM_add (r : Fin m) (M N : Matrix (Orb → Bool) (Orb → Bool) ℂ) :
    locM r (M + N) = locM r M + locM r N := by
  funext y x; simp only [locM, Matrix.add_apply]; split_ifs <;> simp

lemma locM_smul (r : Fin m) (c : ℂ) (M : Matrix (Orb → Bool) (Orb → Bool) ℂ) :
    locM r (c • M) = c • locM r M := by
  funext y x; simp only [locM, Matrix.smul_apply]; split_ifs <;> simp

lemma locM_sum {ι : Type*} (r : Fin m) (s : Finset ι) (f : ι → Matrix (Orb → Bool) (Orb → Bool) ℂ) :
    locM r (∑ i ∈ s, f i) = ∑ i ∈ s, locM r (f i) := by
  funext y x; simp only [locM, Matrix.sum_apply]; split_ifs <;> simp

lemma sum2 {α : Type*} [AddCommMonoid α] (F : SpIdx m → SpIdx m → α)
    (h : ∀ p q, p.1 ≠ q.1 → F p q = 0) :
    ∑ p, ∑ q, F p q = ∑ i : Fin m, ∑ a : Fin 2, ∑ b : Fin 2, F (i, a) (i, b) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact Finset.sum_eq_zero fun b _ => h _ _ (Ne.symm hj)
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma sum4 {α : Type*} [AddCommMonoid α] (F : SpIdx m → SpIdx m → SpIdx m → SpIdx m → α)
    (h : ∀ p q r s, ¬(p.1 = q.1 ∧ q.1 = r.1 ∧ r.1 = s.1) → F p q r s = 0) :
    ∑ p, ∑ q, ∑ r, ∑ s, F p q r s =
      ∑ i : Fin m, ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        F (i, a) (i, b) (i, c) (i, d) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single i]
      · intro l _ hl
        exact Finset.sum_eq_zero fun d _ => h _ _ _ _ (by simp [hl.symm])
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hk
      exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun d _ => h _ _ _ _ (by simp [hk.symm])
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hj
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun d _ => h _ _ _ _ (by simp [hj.symm])
  · intro hi; exact absurd (Finset.mem_univ i) hi

end Blocks

/-- block-diagonal one-electron coefficients of `m` isolated molecules -/
noncomputable def hBlk (B : SBasis) (ds : ℝ) (m : ℕ) : SpIdx m → SpIdx m → ℝ :=
  fun i j => if i.1 = j.1 then hIsoCoef B ds i.2 j.2 else 0

/-- block-diagonal two-electron coefficients `(ij|kl)` of `m` isolated molecules -/
noncomputable def gBlk (B : SBasis) (ds : ℝ) (m : ℕ) : SpIdx m → SpIdx m → SpIdx m → SpIdx m → ℝ :=
  fun p q r s => if p.1 = q.1 ∧ q.1 = r.1 ∧ r.1 = s.1 then gIsoCoef B ds p.2 q.2 r.2 s.2 else 0

open Blocks in
/-- **the sum of isolated Hamiltonians is the second-quantized Hamiltonian with block-diagonal
coefficients**: `H^(0) = Σ_r h^(r) = sqHam (hBlk) (gBlk)`. -/
theorem H0_hIso_eq_sqHam (B : SBasis) (ds : ℝ) (m : ℕ) :
    H0 (hIso B ds) = sqHam (hBlk B ds m) (gBlk B ds m) := by
  unfold H0 hIso sqHam
  simp only [locM_add, locM_sum, locM_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  · -- one-body
    rw [sum2 (fun p q => ∑ σ : Fin 2, (hBlk B ds m p q : ℂ) • wordMat [(true, so p σ), (false, so q σ)])]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun σ _ => ?_
      have e : wordMat [(true, so (i, a) σ), (false, so (i, b) σ)] =
          locM i (locWordMat [(true, ((0 : Fin 1), (a, σ))), (false, ((0 : Fin 1), (b, σ)))]) :=
        wordMat_lift i [(true, ((0 : Fin 1), (a, σ))), (false, ((0 : Fin 1), (b, σ)))] ⟨1, rfl⟩
      rw [e]
      simp [hBlk]
    · intro p q hpq
      refine Finset.sum_eq_zero fun σ _ => ?_
      simp [hBlk, hpq]
  · congr 1
    rw [sum4 (fun p q r s => ∑ σ : Fin 2, ∑ τ : Fin 2,
      (gBlk B ds m p r q s : ℂ) • wordMat [(true, so p σ), (true, so q τ), (false, so s τ), (false, so r σ)])]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun τ _ => ?_
      have e : wordMat [(true, so (i, a) σ), (true, so (i, b) τ), (false, so (i, d) τ), (false, so (i, c) σ)] =
          locM i (locWordMat [(true, ((0 : Fin 1), (a, σ))), (true, ((0 : Fin 1), (b, τ))),
            (false, ((0 : Fin 1), (d, τ))), (false, ((0 : Fin 1), (c, σ)))]) :=
        wordMat_lift i [(true, ((0 : Fin 1), (a, σ))), (true, ((0 : Fin 1), (b, τ))),
            (false, ((0 : Fin 1), (d, τ))), (false, ((0 : Fin 1), (c, σ)))] ⟨2, rfl⟩
      rw [e]
      simp [gBlk]
    · intro p q r s hpq
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
      have : ¬(p.1 = r.1 ∧ r.1 = q.1 ∧ q.1 = s.1) := by
        rintro ⟨a, b, c⟩; exact hpq ⟨a.trans b, b.symm, b.trans c⟩
      simp [gBlk, this]

end Mol
end H2C
end ASQCI
