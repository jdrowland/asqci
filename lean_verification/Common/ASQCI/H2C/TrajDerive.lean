import ASQCI.H2C.GradProd
import ASQCI.H2C.GlobalOptSafeguard
import ASQCI.H2C.JW

/-!
# Derivation of the ADAPT trajectory (Appendix C.2, finite coupling)

For the H₂ chain (`H2Chem`, `m` molecules, pool `pool m`), shows that a run of Algorithm 2 with `C_0 = 1`
and global optimization (`GlobalOpt`) follows the reference trajectory at finite coupling, rather than
assuming it.

* `Acts B r σ`: `B` acts on the paired span as `σ ·` the local pair rotation of molecule `r`;
  `pair_acts`: `gen (pairWord r)` is of this form with `σ = ±1`.
* `select_step`: at a product state with one corrected molecule set `S`, the generator maximizing the
  gradient magnitude is a local pair generator of an uncorrected molecule (case (i) generators have gradient
  `≤ 2ε`, case (ii) are controlled by `H2Traj.gradLoc`; `GradProd`).
* `Lev`, `Inv`, `Inv_zero`, `Inv_succ`: invariant of the trajectory after `j` steps (circuits are product
  states `prodState (φ j)`, selected molecules distinct, uncorrected angles at `phiInit`, corrected angles
  coordinatewise globally optimal for the true `H`); `Inv_succ` uses `GlobalOptSafeguard`.
* `trajectory_derived`: for `h0 : R.C 0 = 1`, `hG : GlobalOpt R`, a perturbation
  `‖H - H⁰ - c‖ ≤ ε` (`hV`, `hε0 : 0 ≤ ε`) with `4ε < gradLoc(φ₀) - 2δ` (`hε1`, selection radius) and
  `3ε < δ` (`hε2`), every `C_j ψ_0` (`j ≤ m`) is a product state `prodState (φ j)`; the first selected
  molecule is `0`, selected molecules are distinct, the untouched ones stay at `phiInit`, and each corrected
  molecule's angle minimizes `qf P.H` over its own angle.
Paper: the reference trajectory `eqn:h2-reference-trajectory` and its perturbation in Appendix
`sec:proof-h2-pooling-advantage`.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C
namespace TrajDerive

variable {m : ℕ}

/-- `B` acts on the paired span as `σ ·` (local pair rotation of molecule `r`) -/
def Acts (B : Op (Cfg m)) (r : Fin m) (σ : ℂ) : Prop :=
  ∀ b : Fin m → Bool, B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ))

lemma pair_acts (r : Fin m) : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ Acts (gen (pairWord r)) r σ := by
  have : pairWord r = Supp.pw r 0 1 0 := rfl
  rw [this]; exact Supp.pair_gen_action r 0 1 0

lemma abs_sigma {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : |σ.re * x| = |x| := by
  rcases hσ with rfl | rfl <;> simp

section sel
variable {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
  {P : Setting (Cfg m)} [Nontrivial (Cfg m)] {c ε : ℝ}

omit [Nontrivial (Cfg m)] in
lemma case_ii_abs (chem : H2Chem h EB EA J Dl w)
    (hV : ∀ v : EuclideanSpace ℂ (Cfg m),
      ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ ε * ‖v‖)
    {B : Op (Cfg m)} (hBa : star B = -B) (hBn : ‖B‖ ≤ 1) {r : Fin m} {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hact : Acts B r σ) (φ : Fin m → ℝ) :
    |(|grad P B (prodState φ)| - |H2Traj.gradLoc EB EA J r φ|)| ≤ 2 * ε := by
  have h1 := GradProd.grad_case_ii chem hV hBa hBn hσ hact φ
  have h2 : |σ.re * H2Traj.gradLoc EB EA J r φ| = |H2Traj.gradLoc EB EA J r φ| := abs_sigma hσ _
  have h3 := abs_abs_sub_abs_le_abs_sub (grad P B (prodState φ)) (-(σ.re * H2Traj.gradLoc EB EA J r φ))
  have h4 : |grad P B (prodState φ) - -(σ.re * H2Traj.gradLoc EB EA J r φ)| ≤ 2 * ε := by
    simpa [sub_neg_eq_add] using h1
  rw [abs_neg, h2] at h3
  linarith

/-- the one-step selection analysis -/
theorem select_step (chem : H2Chem h EB EA J Dl w) (hm : 0 < m)
    (hV : ∀ v : EuclideanSpace ℂ (Cfg m),
      ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ ε * ‖v‖)
    (hε0 : 0 ≤ ε)
    (hε1 : 4 * ε < H2Traj.gradLoc EB EA J (⟨0, hm⟩ : Fin m)
        (H2Traj.phi0 EB EA J (⟨0, hm⟩ : Fin m)) - 2 * H2Pair.dl EB EA)
    (hε2 : 3 * ε < H2Pair.dl EB EA)
    (S : Finset (Fin m)) (hS : S.card < m) (hS0 : S = ∅ ∨ (⟨0, hm⟩ : Fin m) ∈ S)
    (φ : Fin m → ℝ) (hφ : ∀ r ∉ S, φ r = phiInit EB EA J r)
    (hopt : ∀ r ∈ S, ∀ t, qf P.H (prodState φ) ≤ qf P.H (prodState (Function.update φ r t)))
    {A : Op (Cfg m)} (hA : A ∈ pool m)
    (hmax : ∀ B ∈ pool m, |grad P B (prodState φ)| ≤ |grad P A (prodState φ)|) :
    ∃ (r : Fin m) (σ : ℂ), r ∉ S ∧ (σ = 1 ∨ σ = -1) ∧ Acts A r σ ∧ grad P A (prodState φ) ≠ 0 ∧
      (S = ∅ → r = ⟨0, hm⟩) := by
  have hJ := chem.J_pos
  have hd := chem.dl_pos
  obtain ⟨hAa, hAn⟩ := pool_antiherm hA
  set r1 : Fin m := ⟨0, hm⟩ with hr1
  have hphi : ∀ r, phiInit EB EA J r = H2Traj.phi0 EB EA J r1 r := by
    intro r
    by_cases h : r = r1
    · subst h; simp [phiInit, H2Traj.phi0, hr1]
    · have : r.val ≠ 0 := fun h0 => h (Fin.ext (by simpa [hr1] using h0))
      simp [phiInit, H2Traj.phi0, h, this]
  have hgl : ∀ r ∉ S, H2Traj.gradLoc EB EA J r φ = H2Traj.gradLoc EB EA J r (H2Traj.phi0 EB EA J r1) := by
    intro r hr
    rw [H2Traj.gradLoc_eq hJ hd, H2Traj.gradLoc_eq hJ hd, ← hphi r, hφ r hr]
  have hpair : ∀ r, |H2Traj.gradLoc EB EA J r φ| - 2 * ε ≤ |grad P A (prodState φ)| := by
    intro r
    obtain ⟨σ, hσ, hact⟩ := pair_acts r
    have h1 := case_ii_abs chem hV (pool_antiherm (gen_pairWord_mem_pool r)).1
      (pool_antiherm (gen_pairWord_mem_pool r)).2 hσ hact φ
    have h2 := hmax _ (gen_pairWord_mem_pool r)
    have := (abs_le.mp h1).1
    linarith
  have hdich := pool_support hA
  have hother : ∀ r, r ≠ r1 → H2Traj.gradLoc EB EA J r (H2Traj.phi0 EB EA J r1) = 2 * H2Pair.dl EB EA :=
    fun r hr => H2Traj.gradLoc_phi0_other r1 hJ hd hr
  rcases hS0 with hSe | h0S
  · -- first selection
    subst hSe
    have hG := hpair r1
    rw [hgl r1 (by simp)] at hG
    have hGpos : 0 < H2Traj.gradLoc EB EA J r1 (H2Traj.phi0 EB EA J r1) := by linarith
    rw [abs_of_pos hGpos] at hG
    rcases hdich with hz | ⟨r, σ, hσ, hact⟩
    · exfalso
      have := GradProd.grad_case_i chem hV hAn hz φ
      linarith
    · by_cases hr : r = r1
      · subst hr
        refine ⟨r1, σ, by simp, hσ, hact, ?_, fun _ => rfl⟩
        intro h0
        rw [h0] at hG; simp at hG; linarith
      · exfalso
        have h1 := case_ii_abs chem hV hAa hAn hσ hact φ
        rw [hgl r (by simp), hother r hr, abs_of_pos (by linarith : 0 < 2 * H2Pair.dl EB EA)] at h1
        have := (abs_le.mp h1).2
        linarith
  · obtain ⟨r', hr'⟩ : ∃ r', r' ∉ S := by
      by_contra hcon
      push Not at hcon
      have : S = Finset.univ := Finset.eq_univ_of_forall hcon
      rw [this] at hS; simp at hS
    have hne : r' ≠ r1 := fun h => hr' (h ▸ h0S)
    have hG := hpair r'
    rw [hgl r' hr', hother r' hne, abs_of_pos (by linarith : 0 < 2 * H2Pair.dl EB EA)] at hG
    rcases hdich with hz | ⟨r, σ, hσ, hact⟩
    · exfalso
      have := GradProd.grad_case_i chem hV hAn hz φ
      linarith
    · by_cases hr : r ∈ S
      · exfalso
        have := GradProd.grad_case_ii_zero hAa hσ hact φ (hopt r hr)
        rw [this] at hG; simp at hG; linarith
      · refine ⟨r, σ, hr, hσ, hact, ?_, fun h => absurd h (Finset.ne_empty_of_mem h0S)⟩
        intro h0
        rw [h0] at hG; simp at hG; linarith

end sel

lemma sig_re {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : ((σ.re : ℝ) : ℂ) = σ := by
  rcases hσ with rfl | rfl <;> simp

lemma sig_re_pm {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : σ.re = 1 ∨ σ.re = -1 := by
  rcases hσ with rfl | rfl <;> simp

/-- angles of `ansatz` of local pair generators applied to `ψ_0` -/
noncomputable def Fang (EB EA J : ℝ) (n : ℕ) (rr : ℕ → Fin m) (sg : ℕ → ℝ) (θ : Fin n → ℝ) :
    Fin m → ℝ :=
  fun r' => phiInit EB EA J r' - ∑ i : Fin n, if rr i.val = r' then sg i.val * θ i else 0

lemma ansatz_F (EB EA J : ℝ) (A : ℕ → Op (Cfg m)) (rr : ℕ → Fin m) (σs : ℕ → ℂ) (n : ℕ)
    (hact : ∀ i < n, (σs i = 1 ∨ σs i = -1) ∧ Acts (A (i + 1)) (rr i) (σs i)) (θ : Fin n → ℝ) :
    ansatz A n θ (psiInit EB EA J m) = prodState (Fang EB EA J n rr (fun i => (σs i).re) θ) := by
  have := PairExp.ansatz_prodState A (fun i => rr (i - 1)) (fun i => (σs (i - 1)).re) n
    (fun i hi1 hin => by
      obtain ⟨hσ, hac⟩ := hact (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      rw [e] at hac
      refine ⟨sig_re_pm hσ, fun b => ?_⟩
      rw [hac b, sig_re hσ]) θ (phiInit EB EA J)
  unfold psiInit
  rw [this]
  unfold Fang
  congr 1

section traj
variable {h : Matrix (Orb → Bool) (Orb → Bool) ℂ} {EB EA J Dl w : ℝ}
  {P : Setting (Cfg m)} [Nontrivial (Cfg m)] {c ε Λ : ℝ}

def Lev (P : Setting (Cfg m)) (EB EA J : ℝ) (S : Finset (Fin m)) (φ : Fin m → ℝ) : Prop :=
  (∀ r ∉ S, φ r = phiInit EB EA J r) ∧
  ∀ r ∈ S, ∀ t, qf P.H (prodState φ) ≤ qf P.H (prodState (Function.update φ r t))

def Sset (rr : ℕ → Fin m) (n : ℕ) : Finset (Fin m) := (Finset.range n).image rr

omit [Nontrivial (Cfg m)] in
lemma Sset_congr {rr rr' : ℕ → Fin m} {n : ℕ} (h : ∀ i < n, rr i = rr' i) : Sset rr n = Sset rr' n := by
  unfold Sset
  exact Finset.image_congr (fun i hi => h i (Finset.mem_range.mp hi))

def Inv (R : Run P (pool m) Λ (psiInit EB EA J m) m) (hm : 0 < m) (j : ℕ) : Prop :=
  ∃ (rr : ℕ → Fin m) (σs : ℕ → ℂ) (φ : ℕ → Fin m → ℝ),
    (∀ i < j, (σs i = 1 ∨ σs i = -1) ∧ Acts (R.A (i + 1)) (rr i) (σs i)) ∧
    (∀ i < j, ∀ i' < j, rr i = rr i' → i = i') ∧
    (0 < j → rr 0 = ⟨0, hm⟩) ∧
    ∀ j' ≤ j, R.C j' (psiInit EB EA J m) = prodState (φ j') ∧ Lev P EB EA J (Sset rr j') (φ j')

lemma Inv_zero (R : Run P (pool m) Λ (psiInit EB EA J m) m) (hm : 0 < m) (h0 : R.C 0 = 1) :
    Inv R hm 0 := by
  refine ⟨fun _ => ⟨0, hm⟩, fun _ => 1, fun _ => phiInit EB EA J, by simp, by simp, by simp, ?_⟩
  intro j' hj'
  have : j' = 0 := by omega
  subst this
  refine ⟨by simp [h0, psiInit], fun r hr => rfl, ?_⟩
  intro r hr
  simp [Sset] at hr

theorem Inv_succ (chem : H2Chem h EB EA J Dl w) (hm : 0 < m)
    (hV : ∀ v : EuclideanSpace ℂ (Cfg m),
      ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ ε * ‖v‖)
    (hε0 : 0 ≤ ε)
    (hε1 : 4 * ε < H2Traj.gradLoc EB EA J (⟨0, hm⟩ : Fin m)
        (H2Traj.phi0 EB EA J (⟨0, hm⟩ : Fin m)) - 2 * H2Pair.dl EB EA)
    (hε2 : 3 * ε < H2Pair.dl EB EA)
    (R : Run P (pool m) Λ (psiInit EB EA J m) m) (h0 : R.C 0 = 1) (hG : GlobalOpt R)
    {j : ℕ} (hj : j < m) (hI : Inv R hm j) : Inv R hm (j + 1) := by
  obtain ⟨rr, σs, φ, hact, hinj, h0r, hlev⟩ := hI
  obtain ⟨hCj, hL1, hL2⟩ := hlev j le_rfl
  have hScard : (Sset rr j).card < m := by
    calc _ ≤ (Finset.range j).card := Finset.card_image_le
      _ = j := Finset.card_range j
      _ < m := hj
  have hS0 : Sset rr j = ∅ ∨ (⟨0, hm⟩ : Fin m) ∈ Sset rr j := by
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · left; simp [Sset]
    · right; rw [← h0r hjp]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjp)
  obtain ⟨r, σ, hrS, hσ, hactA, hgne, hr0⟩ := select_step chem hm hV hε0 hε1 hε2 (Sset rr j) hScard hS0
    (φ j) hL1 hL2 (R.A_mem j hj)
    (by intro B hB; have := R.A_argmax j hj B hB; rwa [hCj] at this)
  have hgne' : grad P (R.A (j + 1)) (R.C j (psiInit EB EA J m)) ≠ 0 := by rw [hCj]; exact hgne
  obtain ⟨-, hsafe⟩ := GlobalOptSafeguard.safeguard_never_fires R h0 hG
  have hCs := hsafe j hj hgne'
  obtain ⟨θo, hCo, hmin⟩ := hG j hj
  have hnew : ∀ i < j, rr i ≠ r := fun i hi heq =>
    hrS (heq ▸ Finset.mem_image_of_mem rr (Finset.mem_range.mpr hi))
  set rr' : ℕ → Fin m := Function.update rr j r with hrr'
  set σs' : ℕ → ℂ := Function.update σs j σ with hσs'
  have hrr'lt : ∀ i < j, rr' i = rr i := fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
  have hrr'j : rr' j = r := Function.update_self _ _ _
  have hact' : ∀ i < j + 1, (σs' i = 1 ∨ σs' i = -1) ∧ Acts (R.A (i + 1)) (rr' i) (σs' i) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hrr'lt i hlt, hσs', Function.update_of_ne (Nat.ne_of_lt hlt)]; exact hact i hlt
    · rw [hrr'j, hσs', Function.update_self]; exact ⟨hσ, hactA⟩
  have hinj' : ∀ i < j + 1, ∀ i' < j + 1, rr' i = rr' i' → i = i' := by
    intro i hi i' hi' heq
    by_cases hlt : i < j <;> by_cases hlt' : i' < j
    · rw [hrr'lt i hlt, hrr'lt i' hlt'] at heq; exact hinj i hlt i' hlt' heq
    · have e' : i' = j := by omega
      rw [hrr'lt i hlt, e', hrr'j] at heq; exact absurd heq (hnew i hlt)
    · have e : i = j := by omega
      rw [hrr'lt i' hlt', e, hrr'j] at heq; exact absurd heq.symm (hnew i' hlt')
    · omega
  have hF := ansatz_F EB EA J R.A rr' σs' (j + 1) hact'
  set sg' : ℕ → ℝ := fun i => (σs' i).re with hsg'
  have hCnext : R.C (j + 1) (psiInit EB EA J m) = prodState (Fang EB EA J (j + 1) rr' sg' θo) := by
    rw [hCs, hCo, hF]
  refine ⟨rr', σs', Function.update φ (j + 1) (Fang EB EA J (j + 1) rr' sg' θo), hact', hinj', ?_, ?_⟩
  · intro _
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rw [hrr'j]; exact hr0 (by simp [Sset])
    · rw [hrr'lt 0 hjp]; exact h0r hjp
  · intro j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj') with hlt | rfl
    · have hle : j' ≤ j := Nat.lt_succ_iff.mp hlt
      have hS : Sset rr' j' = Sset rr j' := Sset_congr (fun i hi => hrr'lt i (lt_of_lt_of_le hi hle))
      rw [hS, Function.update_of_ne (by omega : j' ≠ j + 1)]
      exact hlev j' hle
    · rw [Function.update_self]
      refine ⟨hCnext, ?_, ?_⟩
      · intro r' hr'
        unfold Fang
        rw [Finset.sum_eq_zero, sub_zero]
        intro i _
        rw [ite_eq_right]
        intro heq
        exact hr' (heq ▸ Finset.mem_image_of_mem rr' (Finset.mem_range.mpr i.2))
      · intro r0 hr0S t
        obtain ⟨k, hk, hkr⟩ := Finset.mem_image.mp hr0S
        have hk' : k < j + 1 := Finset.mem_range.mp hk
        have hsq : sg' k * sg' k = 1 := by
          rcases sig_re_pm (hact' k hk').1 with h | h <;> simp [hsg', h]
        set θ' : Fin (j + 1) → ℝ := fun i => if i.val = k then sg' k * (phiInit EB EA J r0 - t) else θo i
          with hθ'
        have hFθ' : Fang EB EA J (j + 1) rr' sg' θ' =
            Function.update (Fang EB EA J (j + 1) rr' sg' θo) r0 t := by
          funext r'
          by_cases hr : r' = r0
          · subst hr
            rw [Function.update_self]
            unfold Fang
            rw [Finset.sum_eq_single (⟨k, hk'⟩ : Fin (j + 1))]
            · simp [hθ', hkr, ← mul_assoc, hsq]
            · intro i _ hi
              rw [ite_eq_right]
              intro heq
              exact hi (Fin.ext (hinj' i.val i.2 k hk' (by rw [heq, hkr])))
            · simp
          · rw [Function.update_of_ne hr]
            unfold Fang
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hi : rr' i.val = r'
            · have hik : i.val ≠ k := by
                intro hik; apply hr; rw [← hi, hik, hkr]
              simp [hi, hθ', hik]
            · simp [hi]
        have := hmin θ'
        unfold Ecirc at this
        rw [hF θo, hF θ', hFθ'] at this
        exact this

/-- **The ADAPT trajectory is derived**: every run of Algorithm 2 with the singles/doubles pool, `C_0 = 1` and
global optimization, at a perturbation `‖H - H⁰ - c‖ ≤ ε` inside the selection radius, has circuits `C_j|ψ_0⟩`
that are product states, with `j` distinct molecules corrected (molecule `0` first), the others untouched,
and the corrected angles coordinatewise globally optimal for the true `H`. -/
theorem trajectory_derived (chem : H2Chem h EB EA J Dl w) (hm : 0 < m)
    (hV : ∀ v : EuclideanSpace ℂ (Cfg m),
      ‖Matrix.toEuclideanLin (P.H - H0 h - (c : ℂ) • (1 : Matrix (Cfg m) (Cfg m) ℂ)) v‖ ≤ ε * ‖v‖)
    (hε0 : 0 ≤ ε)
    (hε1 : 4 * ε < H2Traj.gradLoc EB EA J (⟨0, hm⟩ : Fin m)
        (H2Traj.phi0 EB EA J (⟨0, hm⟩ : Fin m)) - 2 * H2Pair.dl EB EA)
    (hε2 : 3 * ε < H2Pair.dl EB EA)
    (R : Run P (pool m) Λ (psiInit EB EA J m) m) (h0 : R.C 0 = 1) (hG : GlobalOpt R) :
    ∃ (ord : Fin m → Fin m) (φ : ℕ → Fin m → ℝ), Function.Injective ord ∧
      ord ⟨0, hm⟩ = ⟨0, hm⟩ ∧
      ∀ j ≤ m, R.C j (psiInit EB EA J m) = prodState (φ j) ∧
        (∀ r, r ∉ ord '' {i : Fin m | i.val < j} → φ j r = phiInit EB EA J r) ∧
        ∀ r ∈ ord '' {i : Fin m | i.val < j}, ∀ t : ℝ,
          qf P.H (prodState (φ j)) ≤ qf P.H (prodState (Function.update (φ j) r t)) := by
  have hall : ∀ j, j ≤ m → Inv R hm j := by
    intro j
    induction j with
    | zero => intro _; exact Inv_zero R hm h0
    | succ n ih => intro hn; exact Inv_succ chem hm hV hε0 hε1 hε2 R h0 hG (by omega) (ih (by omega))
  obtain ⟨rr, σs, φ, -, hinj, h0r, hlev⟩ := hall m le_rfl
  have himg : ∀ j ≤ m, ((fun i : Fin m => rr i.val) '' {i : Fin m | i.val < j} : Set (Fin m)) =
      ↑(Sset rr j) := by
    intro j hj
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Sset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.val, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, hi, rfl⟩
  refine ⟨fun i => rr i.val, φ, ?_, h0r hm, ?_⟩
  · intro i i' hii
    exact Fin.ext (hinj i.val i.2 i'.val i'.2 hii)
  · intro j hj
    obtain ⟨hC, hL1, hL2⟩ := hlev j hj
    rw [himg j hj]
    exact ⟨hC, fun r hr => hL1 r (by simpa using hr), fun r hr => hL2 r (by simpa using hr)⟩

end traj
end TrajDerive
end H2C
end ASQCI
