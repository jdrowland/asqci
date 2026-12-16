import ASQCI.H2C.JW
import ASQCI.H2C.Basic

open Finset Matrix ASQCI.Adapt

/-!
# H₂ chain: support of pool generators on paired configurations

On paired configurations every generalized single/double pool generator is either zero between
paired configurations (`pool_support` case (i)) or a local pair rotation on one molecule
(case (ii)).  Proof outline: a word moving `x` to `y` (both paired) changes the occupation set
`D = {u | x u ≠ y u}`; paired-ness makes `D` a union of molecule blocks (`blk_sub`), `D ⊆ {p,q,r,s}`
so singles are impossible, and a nondegenerate double must be exactly one block
(`double_class`): `{r,s}` = occupied orbital pair, `{p,q}` = the empty orbital pair of one molecule.
The JW sign is then `(-1)^Ksg` independent of the other molecules (`action_shape`, via the parity of
the electron count in preceding paired molecules, `Nb_pairedOcc_even`).
-/

namespace ASQCI
namespace H2C
namespace Supp

variable {m : ℕ}

/-- spin partner -/
def spp (t : SO m) : SO m := (t.1, (t.2.1, 1 - t.2.2))
/-- orbital partner -/
def opp (t : SO m) : SO m := (t.1, (1 - t.2.1, t.2.2))
/-- the four spin-orbitals of the molecule of `t` -/
def blk (t : SO m) : Finset (SO m) := {t, spp t, opp t, spp (opp t)}

/-- paired occupation -/
def PO (x : Occ m) : Prop :=
  ∀ r : Fin m, x (r, (0, 0)) = x (r, (0, 1)) ∧ x (r, (1, 0)) = x (r, (1, 1)) ∧
    x (r, (0, 0)) ≠ x (r, (1, 0))

lemma blk_card (t : SO m) : (blk t).card = 4 := by
  obtain ⟨r, o, σ⟩ := t
  fin_cases o <;> fin_cases σ <;> simp [blk, spp, opp]

/-- the set where two occupations differ -/
def Dset (x y : Occ m) : Finset (SO m) := univ.filter (fun u => x u ≠ y u)

lemma blk_sub {x y : Occ m} (hx : PO x) (hy : PO y) {t : SO m} (ht : x t ≠ y t) :
    blk t ⊆ Dset x y := by
  obtain ⟨r, o, σ⟩ := t
  have h1 := hx r
  have h2 := hy r
  intro u hu
  simp only [Dset, mem_filter, mem_univ, true_and]
  fin_cases o <;> fin_cases σ <;> simp [blk, spp, opp] at hu ht ⊢ <;>
    rcases hu with rfl | rfl | rfl | rfl <;> revert h1 h2 ht <;>
    cases x (r, 0, 0) <;> cases x (r, 0, 1) <;> cases x (r, 1, 0) <;> cases x (r, 1, 1) <;>
    cases y (r, 0, 0) <;> cases y (r, 0, 1) <;> cases y (r, 1, 0) <;> cases y (r, 1, 1) <;> decide

lemma po_val {x : Occ m} (hx : PO x) (r : Fin m) (o σ : Fin 2) :
    x (r, (o, σ)) = if o = 0 then x (r, (0, 0)) else !x (r, (0, 0)) := by
  obtain ⟨h1, h2, h3⟩ := hx r
  fin_cases o <;> fin_cases σ <;> simp_all <;>
    (revert h3; cases x (r, 0, 1) <;> cases x (r, 1, 1) <;> decide)

lemma local_comb :
    ∀ (a : Bool) (o1 o2 o3 o4 s1 s2 s3 s4 : Fin 2),
      (if o1 = 0 then a else !a) = true → (if o2 = 0 then a else !a) = true →
      (if o3 = 0 then a else !a) = false → (if o4 = 0 then a else !a) = false →
      (o1, s1) ≠ (o2, s2) → (o3, s3) ≠ (o4, s4) →
      o1 = o2 ∧ s2 = 1 - s1 ∧ o3 = o4 ∧ s4 = 1 - s3 ∧ o3 = 1 - o1 := by decide

lemma D_sub_double {p q r s : SO m} {x y : Occ m}
    (hy : y = Function.update (Function.update (Function.update (Function.update x s false) r false) q true) p true) :
    Dset x y ⊆ ({p, q, r, s} : Finset (SO m)) := by
  intro u hu
  simp only [Dset, mem_filter, mem_univ, true_and] at hu
  by_contra hc
  simp only [mem_insert, mem_singleton, not_or] at hc
  apply hu
  rw [hy]
  simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

lemma D_sub_single {p q : SO m} {x y : Occ m}
    (hy : y = Function.update (Function.update x q false) p true) :
    Dset x y ⊆ ({p, q} : Finset (SO m)) := by
  intro u hu
  simp only [Dset, mem_filter, mem_univ, true_and] at hu
  by_contra hc
  simp only [mem_insert, mem_singleton, not_or] at hc
  apply hu
  rw [hy]
  simp [hc.1, hc.2]

/-- singles never connect two paired configurations -/
theorem single_no_paired {p q : SO m} (hpq : p ≠ q) {x y : Occ m} {t : ℤ}
    (hx : PO x) (hy : PO y) (h : applyWord (singleWord p q) x = some (y, t)) : False := by
  obtain ⟨c1, c2, c3⟩ := JW.single_some hpq h
  have hp : x p ≠ y p := by rw [c3]; simp [c2]
  have h1 := blk_sub hx hy hp
  have h2 := D_sub_single c3
  have h3 := Finset.card_le_card (h1.trans h2)
  rw [blk_card] at h3
  have := Finset.card_le_two (a := p) (b := q)
  omega


/-- shape of a nondegenerate double word connecting two paired configurations -/
theorem double_class {p q r s : SO m} (hpq : p ≠ q) (hrs : r ≠ s)
    (hnd : ¬ ((r = p ∧ s = q) ∨ (r = q ∧ s = p))) {x y : Occ m} {t : ℤ}
    (hx : PO x) (hy : PO y) (h : applyWord (doubleWord p q r s) x = some (y, t)) :
    ∃ (r0 : Fin m) (o σ1 σ2 : Fin 2), r = (r0, (o, σ1)) ∧ s = (r0, (o, 1 - σ1)) ∧
      p = (r0, (1 - o, σ2)) ∧ q = (r0, (1 - o, 1 - σ2)) := by
  obtain ⟨c1, c2, c3, c4, hy'⟩ := JW.double_some h
  have hne : ∃ u, x u ≠ y u := by
    by_contra hcon
    push Not at hcon
    apply hnd
    have hq' : x q = true := by rw [hcon q, hy']; simp [hpq.symm]
    have hp' : x p = true := by rw [hcon p, hy']; simp
    have hq2 : q = r ∨ q = s := by
      by_contra hc
      push Not at hc
      simp [hc.1, hc.2] at c3
      simp_all
    have hp2 : p = r ∨ p = s := by
      by_contra hc
      push Not at hc
      simp [hc.1, hc.2, hpq] at c4
      simp_all
    rcases hq2 with h1 | h1 <;> rcases hp2 with h2 | h2
    · exact absurd (h2.trans h1.symm) hpq
    · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
    · exact absurd (h2.trans h1.symm) hpq
  obtain ⟨u, hu⟩ := hne
  have hb := (blk_sub hx hy hu).trans (D_sub_double hy')
  have hS : (({p, q, r, s} : Finset (SO m))).card ≤ 4 := Finset.card_le_four
  have hEq : blk u = ({p, q, r, s} : Finset (SO m)) :=
    Finset.eq_of_subset_of_card_le (blk_sub hx hy hu |>.trans (D_sub_double hy')) (by rw [blk_card]; exact hS)
  have hcard : (({p, q, r, s} : Finset (SO m))).card = 4 := by rw [← hEq, blk_card]
  have hpr : p ≠ r := by
    rintro rfl
    have : (({p, q, p, s} : Finset (SO m))).card ≤ 3 := by
      have : ({p, q, p, s} : Finset (SO m)) = {p, q, s} := by ext; simp; tauto
      rw [this]; exact Finset.card_le_three
    omega
  have hps : p ≠ s := by
    rintro rfl
    have : (({p, q, r, p} : Finset (SO m))).card ≤ 3 := by
      have : ({p, q, r, p} : Finset (SO m)) = {p, q, r} := by ext; simp; tauto
      rw [this]; exact Finset.card_le_three
    omega
  have hqr : q ≠ r := by
    rintro rfl
    have : (({p, q, q, s} : Finset (SO m))).card ≤ 3 := by
      have : ({p, q, q, s} : Finset (SO m)) = {p, q, s} := by ext; simp
      rw [this]; exact Finset.card_le_three
    omega
  have hqs : q ≠ s := by
    rintro rfl
    have : (({p, q, r, q} : Finset (SO m))).card ≤ 3 := by
      have : ({p, q, r, q} : Finset (SO m)) = {p, q, r} := by ext; simp; tauto
      rw [this]; exact Finset.card_le_three
    omega
  have hfst : ∀ v, v ∈ ({p, q, r, s} : Finset (SO m)) → v.1 = u.1 := by
    intro v hv
    rw [← hEq] at hv
    simp only [blk, spp, opp, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl
  have hp1 := hfst p (by simp)
  have hq1 := hfst q (by simp)
  have hr1 := hfst r (by simp)
  have hs1 := hfst s (by simp)
  have xs : x s = true := c1
  have xr : x r = true := by simpa [Function.update_apply, hrs] using c2
  have xq : x q = false := by simpa [Function.update_apply, hqr, hqs] using c3
  have xp : x p = false := by
    simpa [Function.update_apply, hpr, hps, hpq] using c4
  obtain ⟨rp, op, σp⟩ := p
  obtain ⟨rq, oq, σq⟩ := q
  obtain ⟨rr, or, σr⟩ := r
  obtain ⟨rs, os, σs⟩ := s
  simp only at hp1 hq1 hr1 hs1
  subst hp1 hq1 hr1 hs1
  rw [po_val hx] at xs xr xq xp
  have := local_comb (x (u.1, (0, 0))) or os op oq σr σs σp σq xr xs xp xq
    (by intro h; apply hrs; simp_all) (by intro h; apply hpq; simp_all)
  obtain ⟨e1, e2, e3, e4, e5⟩ := this
  subst e1 e2 e3 e4 e5
  exact ⟨u.1, or, σr, σp, rfl, rfl, rfl, rfl⟩


/-- number of occupied spin-orbitals in molecules strictly before `r` -/
def Nb (x : Occ m) (r : Fin m) : ℕ := (univ.filter (fun q : SO m => q.1 < r ∧ x q = true)).card

/-- local JW count inside a molecule -/
def lbl (y : Orb → Bool) (a : Orb) : ℕ :=
  (univ.filter (fun o' : Orb => 2 * o'.1.val + o'.2.val < 2 * a.1.val + a.2.val ∧ y o' = true)).card

lemma below_split (x : Occ m) (p : SO m) : below x p = Nb x p.1 + lbl (locOcc x p.1) p.2 := by
  classical
  unfold below Nb lbl
  have hU : (univ.filter (fun q : SO m => rank q < rank p ∧ x q = true)) =
      (univ.filter (fun q : SO m => q.1 < p.1 ∧ x q = true)) ∪
      ((univ.filter (fun o' : Orb => 2 * o'.1.val + o'.2.val < 2 * p.2.1.val + p.2.2.val ∧
        locOcc x p.1 o' = true)).image (fun o' => (p.1, o'))) := by
    ext ⟨r', o', σ'⟩
    obtain ⟨pr, po, pσ⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    simp only [rank, locOcc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hr : r' < pr
      · exact Or.inl ⟨hr, h2⟩
      · right
        have : r' = pr := by
          apply Fin.ext
          have := o'.isLt; have := σ'.isLt; have := po.isLt; have := pσ.isLt
          simp only [Fin.not_lt] at hr
          have := Fin.le_def.mp hr
          omega
        subst this
        refine ⟨(o', σ'), ⟨?_, h2⟩, rfl, rfl⟩
        show 2 * o'.val + σ'.val < 2 * po.val + pσ.val
        have := o'.isLt; have := σ'.isLt; have := po.isLt; have := pσ.isLt
        omega
    · rintro (⟨h1, h2⟩ | ⟨⟨o'', σ''⟩, ⟨h1, h2⟩, h3⟩)
      · refine ⟨?_, h2⟩
        have := Fin.lt_def.mp h1
        have := o'.isLt; have := σ'.isLt; have := po.isLt; have := pσ.isLt
        omega
      · simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl, rfl⟩ := h3
        have := o''.isLt; have := σ''.isLt; have := po.isLt; have := pσ.isLt
        refine ⟨?_, h2⟩
        change 2 * o''.val + σ''.val < 2 * po.val + pσ.val at h1
        omega
  rw [hU, card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simpa using h)]
  rw [Finset.disjoint_left]
  intro u hu hu2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu hu2
  obtain ⟨o', -, rfl⟩ := hu2
  exact absurd hu.1 (lt_irrefl _)


lemma Nb_update (x : Occ m) (r : Fin m) (v : SO m) (hv : ¬ v.1 < r) (c : Bool) :
    Nb (Function.update x v c) r = Nb x r := by
  unfold Nb
  congr 1
  apply Finset.filter_congr
  intro q _
  by_cases hq : q.1 < r
  · have : q ≠ v := fun h => hv (h ▸ hq)
    simp [Function.update_of_ne this]
  · simp [hq]

lemma locOcc_update (x : Occ m) (r : Fin m) (v : SO m) (hv : v.1 = r) (c : Bool) :
    locOcc (Function.update x v c) r = Function.update (locOcc x r) v.2 c := by
  subst hv
  funext o
  by_cases h : o = v.2
  · subst h; simp [locOcc]
  · have : (v.1, o) ≠ v := fun h' => h (by simpa using congrArg Prod.snd h')
    simp [locOcc, Function.update_of_ne this, Function.update_of_ne h]

lemma Nb_pairedOcc_even (b : Fin m → Bool) (r : Fin m) : Even (Nb (pairedOcc b) r) := by
  classical
  unfold Nb
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have : ∀ r' : Fin m, (∑ y : Orb, if (r', y).1 < r ∧ pairedOcc b (r', y) = true then 1 else 0) =
      2 * (∑ o : Fin 2, if r' < r ∧ pairedOcc b (r', (o, 0)) = true then 1 else 0) := by
    intro r'
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [Fin.sum_univ_two]
    simp only [pairedOcc]
    split_ifs <;> simp_all
  simp_rw [this, ← Finset.mul_sum]
  exact even_two_mul _


/-- local configuration with orbital `o` doubly occupied -/
def occL (o : Fin 2) : Orb → Bool := fun o' => decide (o'.1 = o)

/-- the exponent of the JW sign of the local pair word -/
def Ksg (o σ1 σ2 : Fin 2) : ℕ :=
  lbl (occL o) (o, 1 - σ1) +
  lbl (Function.update (occL o) (o, 1 - σ1) false) (o, σ1) +
  lbl (Function.update (Function.update (occL o) (o, 1 - σ1) false) (o, σ1) false) (1 - o, 1 - σ2) +
  lbl (Function.update (Function.update (Function.update (occL o) (o, 1 - σ1) false) (o, σ1) false)
      (1 - o, 1 - σ2) true) (1 - o, σ2)

lemma fin2_facts : (∀ a : Fin 2, a ≠ 1 - a) ∧ (∀ a : Fin 2, 1 - a ≠ a) ∧ (∀ a : Fin 2, 1 - (1 - a) = a) := by
  decide

lemma applyLadder_step (o' : Ladder m) (z : Occ m) (n : ℤ) (h : z o'.2 = !o'.1) :
    applyLadder o' (some (z, n)) = some (Function.update z o'.2 o'.1, n * (-1) ^ below z o'.2) := by
  cases o' with
  | mk a p => cases a <;> simp_all [applyLadder]

theorem action_shape (r0 : Fin m) (o σ1 σ2 : Fin 2) (x : Occ m) (hN : Even (Nb x r0))
    (hx : locOcc x r0 = occL o) :
    applyWord (doubleWord (r0, (1 - o, σ2)) (r0, (1 - o, 1 - σ2)) (r0, (o, σ1)) (r0, (o, 1 - σ1))) x =
      some (Function.update (Function.update (Function.update (Function.update x (r0, (o, 1 - σ1)) false)
        (r0, (o, σ1)) false) (r0, (1 - o, 1 - σ2)) true) (r0, (1 - o, σ2)) true,
        (-1) ^ Ksg o σ1 σ2) := by
  obtain ⟨f1, f2, f3⟩ := fin2_facts
  have hxv : ∀ o' : Orb, x (r0, o') = decide (o'.1 = o) := fun o' => congrFun hx o'
  have n1 : (r0, (o, σ1)) ≠ (r0, (o, 1 - σ1)) := by simpa using f1 σ1
  have n2 : (r0, (1 - o, 1 - σ2)) ≠ (r0, (o, σ1)) := by
    simp only [ne_eq, Prod.mk.injEq, true_and, not_and]; intro h; exact absurd h (by simpa using f2 o)
  have n3 : (r0, (1 - o, 1 - σ2)) ≠ (r0, (o, 1 - σ1)) := by
    simp only [ne_eq, Prod.mk.injEq, true_and, not_and]; intro h; exact absurd h (by simpa using f2 o)
  have n4 : (r0, (1 - o, σ2)) ≠ (r0, (1 - o, 1 - σ2)) := by simpa using f1 σ2
  have n5 : (r0, (1 - o, σ2)) ≠ (r0, (o, σ1)) := by
    simp only [ne_eq, Prod.mk.injEq, true_and, not_and]; intro h; exact absurd h (by simpa using f2 o)
  have n6 : (r0, (1 - o, σ2)) ≠ (r0, (o, 1 - σ1)) := by
    simp only [ne_eq, Prod.mk.injEq, true_and, not_and]; intro h; exact absurd h (by simpa using f2 o)
  have hxs : x (r0, (o, 1 - σ1)) = true := by simp [hxv]
  have hxr : x (r0, (o, σ1)) = true := by simp [hxv]
  have hxq : x (r0, (1 - o, 1 - σ2)) = false := by
    rw [hxv]; simpa using f2 o
  have hxp : x (r0, (1 - o, σ2)) = false := by
    rw [hxv]; simpa using f2 o
  -- signs
  have hsgn : ∀ (z : Occ m) (c : Bool) (v : SO m), v.1 = r0 → Even (Nb z r0) →
      Even (Nb (Function.update z v c) r0) := by
    intro z c v hv hz
    rw [Nb_update z r0 v (by rw [hv]; exact lt_irrefl _)]; exact hz
  have hl : ∀ (z : Occ m) (c : Bool) (v : SO m), v.1 = r0 →
      locOcc (Function.update z v c) r0 = Function.update (locOcc z r0) v.2 c :=
    fun z c v hv => locOcc_update z r0 v hv c
  have hpow : ∀ (z : Occ m) (p : SO m), p.1 = r0 → Even (Nb z r0) →
      (-1 : ℤ) ^ below z p = (-1) ^ lbl (locOcc z r0) p.2 := by
    intro z p hp hz
    have h' : Even (Nb z p.1) := by rw [hp]; exact hz
    rw [below_split, pow_add, h'.neg_one_pow, one_mul, hp]
  have e0 : applyWord (doubleWord (r0, (1 - o, σ2)) (r0, (1 - o, 1 - σ2)) (r0, (o, σ1)) (r0, (o, 1 - σ1))) x =
      applyLadder (true, (r0, (1 - o, σ2))) (applyLadder (true, (r0, (1 - o, 1 - σ2)))
        (applyLadder (false, (r0, (o, σ1))) (applyLadder (false, (r0, (o, 1 - σ1))) (some (x, 1))))) := rfl
  rw [e0, applyLadder_step (false, (r0, (o, 1 - σ1))) x 1 (by simpa using hxs)]
  rw [applyLadder_step (false, (r0, (o, σ1))) _ _ (by simpa [Function.update_apply, n1] using hxr)]
  rw [applyLadder_step (true, (r0, (1 - o, 1 - σ2))) _ _
    (by simp [n2, n3, hxq])]
  rw [applyLadder_step (true, (r0, (1 - o, σ2))) _ _
    (by simp [n4, n5, n6, hxp])]
  congr 2
  have hN1 := hsgn x false (r0, (o, 1 - σ1)) rfl hN
  have hN2 := hsgn _ false (r0, (o, σ1)) rfl hN1
  have hN3 := hsgn _ true (r0, (1 - o, 1 - σ2)) rfl hN2
  rw [hpow _ _ rfl hN3, hpow _ _ rfl hN2, hpow _ _ rfl hN1, hpow _ _ rfl hN]
  repeat rw [hl _ _ _ rfl]
  rw [hx]
  unfold Ksg
  simp only [pow_add, mul_assoc, one_mul]


/-! ### matrix entries -/

lemma gen_apply_single (w : List (Ladder m)) (x y : Cfg m) :
    gen w (EuclideanSpace.single x (1 : ℂ)) y = wordMat w y x - (starRingEnd ℂ) (wordMat w x y) := by
  unfold gen
  have := LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ)
    (wordMat w - (wordMat w).conjTranspose)) (EuclideanSpace.single x (1 : ℂ))
  rw [show ((Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ)) (wordMat w - (wordMat w).conjTranspose))
      (EuclideanSpace.single x (1 : ℂ)) = Matrix.toEuclideanLin (wordMat w - (wordMat w).conjTranspose)
      (EuclideanSpace.single x (1 : ℂ)) from this]
  simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Matrix.conjTranspose_apply]

lemma inner_single_gen (w : List (Ladder m)) (x y : Cfg m) :
    inner ℂ (EuclideanSpace.single y (1 : ℂ)) (gen w (EuclideanSpace.single x (1 : ℂ))) =
      wordMat w y x - (starRingEnd ℂ) (wordMat w x y) := by
  rw [EuclideanSpace.inner_single_left]; simp [gen_apply_single]


/-! ### action of the local pair words on paired configurations -/

/-- the local pair word of the classification -/
def pw (r0 : Fin m) (o σ1 σ2 : Fin 2) : List (Ladder m) :=
  doubleWord (r0, (1 - o, σ2)) (r0, (1 - o, 1 - σ2)) (r0, (o, σ1)) (r0, (o, 1 - σ1))

lemma X4_eq (r0 : Fin m) (o σ1 σ2 : Fin 2) (b : Fin m → Bool) (hb : b r0 = decide (o = 1)) :
    Function.update (Function.update (Function.update (Function.update (pairedOcc b) (r0, (o, 1 - σ1)) false)
        (r0, (o, σ1)) false) (r0, (1 - o, 1 - σ2)) true) (r0, (1 - o, σ2)) true =
      pairedOcc (Function.update b r0 (!decide (o = 1))) := by
  funext ⟨r', o', σ'⟩
  by_cases hr : r' = r0
  · subst hr
    fin_cases o <;> fin_cases σ1 <;> fin_cases σ2 <;> fin_cases o' <;> fin_cases σ' <;>
      simp [pairedOcc]
  · simp [pairedOcc, hr]

lemma colAct (r0 : Fin m) (o σ1 σ2 : Fin 2) (b : Fin m → Bool) :
    applyWord (pw r0 o σ1 σ2) (pairedOcc b) =
      if b r0 = decide (o = 1) then
        some (pairedOcc (Function.update b r0 (!decide (o = 1))), (-1 : ℤ) ^ Ksg o σ1 σ2) else none := by
  split_ifs with hb
  · have hloc : locOcc (pairedOcc b) r0 = occL o := by
      funext o'
      simp only [locOcc, pairedOcc, occL, hb]
      fin_cases o <;> simp
    rw [pw, action_shape r0 o σ1 σ2 _ (Nb_pairedOcc_even b r0) hloc, X4_eq r0 o σ1 σ2 b hb]
  · have hs : pairedOcc b (r0, (o, 1 - σ1)) = false := by
      simp only [pairedOcc]
      revert hb
      cases hbb : b r0 <;> fin_cases o <;> simp
    simp [pw, doubleWord, applyWord, applyLadder, hs]


lemma zc_val (b : Fin m → Bool) : (zc b).1 = pairedOcc b := rfl

lemma zc_eq_iff (b b' : Fin m → Bool) : zc b = zc b' ↔ b = b' := ⟨fun h => zc_injective h, fun h => h ▸ rfl⟩

lemma W_col (r0 : Fin m) (o σ1 σ2 : Fin 2) (b : Fin m → Bool) (y : Cfg m) :
    wordMat (pw r0 o σ1 σ2) y (zc b) =
      if b r0 = decide (o = 1) ∧ y = zc (Function.update b r0 (!decide (o = 1))) then
        (((-1 : ℤ) ^ Ksg o σ1 σ2 : ℤ) : ℂ) else 0 := by
  unfold wordMat
  rw [zc_val, colAct]
  by_cases hb : b r0 = decide (o = 1)
  · simp only [hb, ite_true, true_and]
    by_cases hy : y = zc (Function.update b r0 (!decide (o = 1)))
    · subst hy; simp [zc_val]
    · have : ¬ (pairedOcc (Function.update b r0 (!decide (o = 1))) = y.1) := by
        intro h; apply hy; exact Subtype.ext h.symm
      simp [hy, this]
  · simp [hb]

lemma W_row (r0 : Fin m) (o σ1 σ2 : Fin 2) (b : Fin m → Bool) (y : Cfg m) :
    wordMat (pw r0 o σ1 σ2) (zc b) y =
      if b r0 = !decide (o = 1) ∧ y = zc (Function.update b r0 (decide (o = 1))) then
        (((-1 : ℤ) ^ Ksg o σ1 σ2 : ℤ) : ℂ) else 0 := by
  have key : b r0 = !decide (o = 1) →
      wordMat (pw r0 o σ1 σ2) (zc b) (zc (Function.update b r0 (decide (o = 1)))) =
        (((-1 : ℤ) ^ Ksg o σ1 σ2 : ℤ) : ℂ) := by
    intro hb
    rw [W_col]
    have h1 : Function.update (Function.update b r0 (decide (o = 1))) r0 (!decide (o = 1)) = b := by
      rw [Function.update_idem, ← hb, Function.update_eq_self]
    simp [h1]
  by_cases hc : b r0 = !decide (o = 1) ∧ y = zc (Function.update b r0 (decide (o = 1)))
  · rw [ite_eq_left hc, hc.2]; exact key hc.1
  · rw [ite_eq_right hc]
    by_contra hne
    apply hc
    obtain ⟨t, h, -⟩ := JW.wordMat_ne _ _ _ hne
    have hb : b r0 = !decide (o = 1) := by
      obtain ⟨-, -, -, -, hy⟩ := JW.double_some h
      have hp : (zc b).1 (r0, (1 - o, σ2)) = true := by rw [hy]; simp
      rw [zc_val] at hp
      simp only [pairedOcc, decide_eq_true_eq] at hp
      revert hp
      cases hbb : b r0 <;> fin_cases o <;> simp
    refine ⟨hb, ?_⟩
    have := JW.wordMat_row (pw r0 o σ1 σ2) (zc b) y (zc (Function.update b r0 (decide (o = 1))))
      hne (by rw [key hb]; simp)
    exact this

theorem pair_gen_action (r0 : Fin m) (o σ1 σ2 : Fin 2) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ b : Fin m → Bool,
      gen (pw r0 o σ1 σ2) (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r0 = true then -(EuclideanSpace.single (zc (Function.update b r0 false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r0 true)) (1 : ℂ)) := by
  have hs := neg_one_pow_eq_or ℂ (Ksg o σ1 σ2)
  refine ⟨if o = 0 then (-1 : ℂ) ^ Ksg o σ1 σ2 else -(-1 : ℂ) ^ Ksg o σ1 σ2, ?_, ?_⟩
  · split_ifs <;> rcases hs with h | h <;> simp [h]
  · intro b
    ext y
    rw [gen_apply_single, W_col, W_row]
    fin_cases o <;> cases hb : b r0 <;>
      simp [PiLp.single_apply] <;> split_ifs <;> simp


lemma po_zc (b : Fin m → Bool) : PO (zc b).1 := (isPaired_iff (zc b)).1 ⟨b, rfl⟩

lemma inner_zero_of (w : List (Ladder m)) (h : ∀ b b' : Fin m → Bool, wordMat w (zc b') (zc b) = 0) :
    ∀ b b' : Fin m → Bool,
      inner ℂ (EuclideanSpace.single (zc b') (1 : ℂ)) (gen w (EuclideanSpace.single (zc b) (1 : ℂ))) = 0 := by
  intro b b'
  rw [inner_single_gen, h b' b, h b b']
  simp

end Supp

open Supp in
/-- **Support lemma for the pool on paired configurations** (App. C.2: "all remaining transfer
gradients vanish: these operators map the span of products of `|B²⟩`, `|A²⟩` into its orthogonal
complement or annihilate it").  For every pool generator `B`, either `B` has no matrix element
between paired configurations (case (i)), or there are a molecule `r` and a sign `σ = ±1` such that
on the paired span `B` acts exactly as the local pair rotation: `B |z(b)⟩ = σ |z(b[r := A])⟩` if
`b r = B`, and `B |z(b)⟩ = -σ |z(b[r := B])⟩` if `b r = A`.

Orientation: in the coefficient basis `(B², A²) = (false, true)` of molecule `r`, `σ = 1` acts as
the matrix `!![0, -1; 1, 0] = -amat` (`amat = !![0,1;-1,0]` of `Trajectory.lean`), i.e. as
`σ • locOp r (-amat)`; so `e^{t B} η(θ) = η(θ - σ t)` on molecule `r` (with `η θ = ![cos θ, -sin θ]`). -/
theorem pool_support {m : ℕ} {B : Op (Cfg m)} (hB : B ∈ pool m) :
    (∀ b b' : Fin m → Bool,
      inner ℂ (EuclideanSpace.single (zc b') (1 : ℂ)) (B (EuclideanSpace.single (zc b) (1 : ℂ))) = 0) ∨
    (∃ (r : Fin m) (σ : ℂ), (σ = 1 ∨ σ = -1) ∧ ∀ b : Fin m → Bool,
      B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ))) := by
  rcases mem_pool_cases hB with ⟨p, q, hs, rfl⟩ | ⟨p, q, r, s, hd, rfl⟩
  · left
    apply inner_zero_of
    intro b b'
    by_contra hne
    obtain ⟨t, h, -⟩ := JW.wordMat_ne _ _ _ hne
    exact single_no_paired hs.1 (po_zc b) (po_zc b') h
  · by_cases hnd : (r = p ∧ s = q) ∨ (r = q ∧ s = p)
    · left
      have h0 : gen (doubleWord p q r s) = 0 :=
        JW.gen_eq_zero_of_herm _ (JW.mat_herm_of_diag _ (fun x y t h => JW.double_diag hd.1 hd.2.1 hnd h))
      intro b b'
      simp [h0]
    · by_cases hex : ∃ b b' : Fin m → Bool, wordMat (doubleWord p q r s) (zc b') (zc b) ≠ 0
      · right
        obtain ⟨b, b', hne⟩ := hex
        obtain ⟨t, h, -⟩ := JW.wordMat_ne _ _ _ hne
        obtain ⟨r0, o, σ1, σ2, rfl, rfl, rfl, rfl⟩ :=
          double_class hd.1 hd.2.1 hnd (po_zc b) (po_zc b') h
        obtain ⟨σ, hσ, hact⟩ := pair_gen_action r0 o σ1 σ2
        exact ⟨r0, σ, hσ, hact⟩
      · left
        apply inner_zero_of
        intro b b'
        by_contra hne
        exact hex ⟨b, b', hne⟩

end H2C
end ASQCI
