import ASQCI.H2C.Support

/-!
# Exponentials of local pair generators on product states

The pair generator of molecule `r` acts on the paired span as a rotation by `σ = ±1` times the angle, so
`e^{tB}` shifts the angle `φ_r ↦ φ_r - σ t` of the product state `prodState φ` and leaves other
molecules untouched.
* `Pr`, `flp`, `cf`, `prod_split`, `prodState_update_eq`, `Pr_flp`: coefficient bookkeeping for the
  product state (product over the other molecules, flip of molecule `r`).
* `B_sum`, `cf_deriv`, `flow_hasDeriv`: the curve `t ↦ prodState (update φ r (φ r - σ t))` solves
  `ẋ = B x`.
* `ev_prodState`: `ev B t (prodState φ) = prodState (update φ r (φ r - σ t))` (by ODE uniqueness).
* `ansatz_prodState`: the ADAPT ansatz `ansatz A j θ` of local pair generators acts on `prodState φ` by
  shifting each selected molecule's angle by `-∑ sg · θ`.
Used by `GradProd` and `TrajDerive`.
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C
namespace PairExp

variable {m : ℕ}

/-- product of the other molecules' factors -/
noncomputable def Pr (φ : Fin m → ℝ) (r : Fin m) (b : Fin m → Bool) : ℝ :=
  ∏ r' ∈ univ.erase r, H2Pair.eta (φ r') (if b r' then 1 else 0)

lemma Pr_update (φ : Fin m → ℝ) (r : Fin m) (b : Fin m → Bool) (a : Bool) :
    Pr φ r (Function.update b r a) = Pr φ r b := by
  unfold Pr
  apply Finset.prod_congr rfl
  intro r' hr'
  have : r' ≠ r := (Finset.mem_erase.1 hr').1
  simp [Function.update_of_ne this]

lemma Pr_updφ (φ : Fin m → ℝ) (r : Fin m) (b : Fin m → Bool) (θ : ℝ) :
    Pr (Function.update φ r θ) r b = Pr φ r b := by
  unfold Pr
  apply Finset.prod_congr rfl
  intro r' hr'
  have : r' ≠ r := (Finset.mem_erase.1 hr').1
  simp [Function.update_of_ne this]

lemma prod_split (φ : Fin m → ℝ) (r : Fin m) (b : Fin m → Bool) :
    ∏ r', H2Pair.eta (φ r') (if b r' then 1 else 0)
      = H2Pair.eta (φ r) (if b r then 1 else 0) * Pr φ r b := by
  unfold Pr
  rw [Finset.mul_prod_erase univ (fun r' => H2Pair.eta (φ r') (if b r' then 1 else 0)) (mem_univ r)]

/-- flip bit r -/
def flp (r : Fin m) (b : Fin m → Bool) : Fin m → Bool := Function.update b r (!b r)

lemma flp_inv (r : Fin m) : Function.Involutive (flp r) := by
  intro b; funext i
  by_cases h : i = r
  · subst h; simp [flp]
  · simp [flp, Function.update_of_ne h]

/-- coefficient of the product state with molecule r at angle θ -/
noncomputable def cf (φ : Fin m → ℝ) (r : Fin m) (θ : ℝ) (b : Fin m → Bool) : ℝ :=
  H2Pair.eta θ (if b r then 1 else 0) * Pr φ r b

lemma prodState_update_eq (φ : Fin m → ℝ) (r : Fin m) (θ : ℝ) :
    prodState (Function.update φ r θ)
      = ∑ b : Fin m → Bool, ((cf φ r θ b : ℝ) : ℂ) • EuclideanSpace.single (zc b) (1 : ℂ) := by
  unfold prodState
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  rw [prod_split _ r b, Pr_updφ, cf]
  simp


lemma flp_r (r : Fin m) (b : Fin m → Bool) : flp r b r = !b r := by simp [flp]

lemma Pr_flp (φ : Fin m → ℝ) (r : Fin m) (b : Fin m → Bool) : Pr φ r (flp r b) = Pr φ r b :=
  Pr_update φ r b _

section act
variable {B : Op (Cfg m)} {r : Fin m} {σ : ℂ}

lemma B_sum
    (hact : ∀ b : Fin m → Bool,
      B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ)))
    (c : (Fin m → Bool) → ℝ) :
    B (∑ b : Fin m → Bool, ((c b : ℝ) : ℂ) • EuclideanSpace.single (zc b) (1 : ℂ))
      = ∑ b : Fin m → Bool, (σ * (if b r = true then 1 else -1) * ((c (flp r b) : ℝ) : ℂ)) •
          EuclideanSpace.single (zc b) (1 : ℂ) := by
  rw [map_sum]
  have h1 : ∀ b : Fin m → Bool, B (((c b : ℝ) : ℂ) • EuclideanSpace.single (zc b) (1 : ℂ))
      = (((c b : ℝ) : ℂ) * σ * (if b r = true then -1 else 1)) • EuclideanSpace.single (zc (flp r b)) (1 : ℂ) := by
    intro b
    rw [map_smul, hact b]
    cases hb : b r <;> simp [flp, hb, smul_smul, mul_comm]
  simp_rw [h1]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm (flp r) (flp_inv r))]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Function.Involutive.coe_toPerm, flp_inv r b, flp_r]
  cases hb : b r <;> simp <;> ring_nf


lemma cf_deriv (φ : Fin m → ℝ) (r : Fin m) (s : ℝ) (b : Fin m → Bool) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cf φ r (φ r - s * t) b)
      (s * (if b r = true then 1 else -1) * cf φ r (φ r - s * t) (flp r b)) t := by
  have hin : HasDerivAt (fun t : ℝ => φ r - s * t) (-s) t := by
    simpa using ((hasDerivAt_id t).const_mul s).const_sub (φ r)
  have hc := (Real.hasDerivAt_cos (φ r - s * t)).comp t hin
  have hs := (Real.hasDerivAt_sin (φ r - s * t)).comp t hin
  cases hb : b r
  · have := (hc.mul_const (Pr φ r b))
    simp only [cf, H2Pair.eta, flp_r, hb, Pr_flp]
    convert this using 1
    · simp
    · simp; ring
  · have := (hs.neg.mul_const (Pr φ r b))
    simp only [cf, H2Pair.eta, flp_r, hb, Pr_flp]
    convert this using 1
    · simp
    · simp; ring


lemma flow_hasDeriv
    (hact : ∀ b : Fin m → Bool,
      B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ)))
    (s : ℝ) (hσ : σ = (s : ℂ)) (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => prodState (Function.update φ r (φ r - s * t)))
      (B (prodState (Function.update φ r (φ r - s * t)))) t := by
  have e : (fun t : ℝ => prodState (Function.update φ r (φ r - s * t)))
      = fun t => ∑ b : Fin m → Bool, ((cf φ r (φ r - s * t) b : ℝ) : ℂ) •
          EuclideanSpace.single (zc b) (1 : ℂ) := by
    funext t; exact prodState_update_eq φ r _
  rw [e, prodState_update_eq, B_sum hact]
  apply HasDerivAt.fun_sum
  intro b _
  apply HasDerivAt.smul_const
  have := (cf_deriv φ r s b t).ofReal_comp
  convert this using 1
  rw [hσ]; cases b r <;> simp

end act


/-- **Exponential of a local pair generator on a product state.** -/
theorem ev_prodState {B : Op (Cfg m)} {r : Fin m} {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hact : ∀ b : Fin m → Bool,
      B (EuclideanSpace.single (zc b) (1 : ℂ)) =
        σ • (if b r = true then -(EuclideanSpace.single (zc (Function.update b r false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b r true)) (1 : ℂ)))
    (φ : Fin m → ℝ) (t : ℝ) :
    ev B t (prodState φ) = prodState (Function.update φ r (φ r - σ.re * t)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, σ = (s : ℂ) := by
    rcases hσ with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  have hre : σ.re = s := by rw [hs]; simp
  rw [hre]
  have key : (fun t : ℝ => ev B t (prodState φ))
      = fun t : ℝ => prodState (Function.update φ r (φ r - s * t)) := by
    refine ODE_solution_unique_univ (v := fun _ x => B x) (s := fun _ => Set.univ)
      (K := ‖B‖₊) (t₀ := 0) ?_ ?_ ?_ ?_
    · intro t; exact B.lipschitzWith.lipschitzOnWith
    · intro t; exact ⟨hasDerivAt_ev B _ t, trivial⟩
    · intro t; exact ⟨flow_hasDeriv hact s hs φ t, trivial⟩
    · simp [ev_zero]
  exact congrFun key t


/-- **The ADAPT ansatz of local pair generators acts on product states by shifting angles**:
generator `i` is `σ_i` times the local pair rotation of molecule `rr i` (`σ_i = ±1` real). -/
theorem ansatz_prodState (A : ℕ → Op (Cfg m)) (rr : ℕ → Fin m) (sg : ℕ → ℝ) (j : ℕ)
    (hact : ∀ i, 1 ≤ i → i ≤ j → (sg i = 1 ∨ sg i = -1) ∧ ∀ b : Fin m → Bool,
      A i (EuclideanSpace.single (zc b) (1 : ℂ)) =
        (sg i : ℂ) • (if b (rr i) = true then -(EuclideanSpace.single (zc (Function.update b (rr i) false)) (1 : ℂ))
          else EuclideanSpace.single (zc (Function.update b (rr i) true)) (1 : ℂ)))
    (θ : Fin j → ℝ) (φ : Fin m → ℝ) :
    ansatz A j θ (prodState φ) = prodState (fun r' =>
      φ r' - ∑ i : Fin j, if rr (i.val + 1) = r' then sg (i.val + 1) * θ i else 0) := by
  induction j with
  | zero => simp [ansatz]
  | succ j ih =>
    have ih' := ih (fun i hi hj => hact i hi (by omega)) (fun i => θ i.castSucc)
    obtain ⟨hs, ha⟩ := hact (j + 1) (by omega) le_rfl
    have hs' : (sg (j+1) : ℂ) = 1 ∨ (sg (j+1) : ℂ) = -1 := by
      rcases hs with h | h <;> simp [h]
    simp only [ansatz, mul_apply_eq_comp]
    rw [ih', ev_prodState hs' ha]
    congr 1
    funext r'
    rw [Fin.sum_univ_castSucc]
    by_cases h : r' = rr (j + 1)
    · subst h; simp [Function.update_self]; ring
    · simp [Function.update_of_ne h, Ne.symm h]

end PairExp
end H2C
end ASQCI
