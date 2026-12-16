import Mathlib
import ASQCI.Core.Setting

/-!
# ADAPT circuits: gradient, second-order bound and the run model

Operator-level formalization of Algorithm 2 (ADAPT) on the sector space `ℂ^Z`.
* `hasDerivAt_energy` (eqn:adapt-gradient): the energy gradient `⟨ψ|[H,A]|ψ⟩` along `e^{θA}`;
* `taylor_energy`: the second-order bound `E(θ) ≤ E(0) + g θ + Λ θ²` for `‖A‖ ≤ 1`, `Λ ≥ W`;
* `step`, `Run`: one iteration and a whole run of Algorithm 2, with the optimiser treated as an
  arbitrary unitary, so that only the fallback step guarantees decrease (`step_decrease`);
* `energy_decrease`, `energy_antitone`, `E0_le_energy`, `decrease_residual` (under the pool
  condition, eqn:adapt-pool-condition); `exists_run` shows the hypotheses of `Run` are satisfiable.
-/
open scoped InnerProductSpace ComplexOrder
namespace ASQCI
namespace Adapt
variable {Z : Type*} [Fintype Z] [DecidableEq Z]
-- instance synthesis for operators on `EuclideanSpace` exceeds the default heartbeat budget
set_option synthInstance.maxHeartbeats 400000

/-- operators on the (finite-dimensional) symmetry-sector space `ℂ^Z` -/
abbrev Op (Z : Type*) [Fintype Z] := EuclideanSpace ℂ Z →L[ℂ] EuclideanSpace ℂ Z

/-- `e^{θ A}` for a real parameter `θ`. -/
noncomputable def ev (A : Op Z) (θ : ℝ) : Op Z := NormedSpace.exp (θ • A)

/-- commutator `[M, A] = M A - A M` -/
noncomputable def comm (M A : Op Z) : Op Z := M * A - A * M

omit [DecidableEq Z] in
lemma hasDerivAt_ev (A : Op Z) (ψ : EuclideanSpace ℂ Z) (t : ℝ) :
    HasDerivAt (fun θ : ℝ => ev A θ ψ) (A (ev A t ψ)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  let L : Op Z →L[ℝ] EuclideanSpace ℂ Z :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ Z) ψ).restrictScalars ℝ
  have := L.hasFDerivAt.comp_hasDerivAt t h
  have e1 : (fun θ : ℝ => ev A θ ψ) = L ∘ fun u : ℝ => NormedSpace.exp (u • A) := rfl
  have e2 : A (ev A t ψ) = L (A * NormedSpace.exp (t • A)) := rfl
  rw [e1, e2]; exact this

omit [DecidableEq Z] in
lemma ev_unitary (A : Op Z) (hA : star A = -A) (θ : ℝ) : ev A θ ∈ unitary (Op Z) := by
  have h1 : star (((-Complex.I) * θ) • A) = ((-Complex.I) * θ) • A := by
    rw [star_smul, hA]; simp
  have h2 := selfAdjoint.expUnitary_coe (⟨_, h1⟩ : selfAdjoint (Op Z))
  have h3 : Complex.I • (((-Complex.I) * θ) • A) = θ • A := by
    rw [smul_smul]
    have : (Complex.I * ((-Complex.I) * (θ:ℂ))) = (θ:ℂ) := by ring_nf; simp
    rw [this]; exact (Complex.coe_smul θ A)
  simp only [h3] at h2
  rw [show ev A θ = _ from h2.symm]
  exact (selfAdjoint.expUnitary _).property

omit [DecidableEq Z] in
lemma unitary_apply_norm {U : Op Z} (hU : U ∈ unitary (Op Z)) (ψ : EuclideanSpace ℂ Z) :
    ‖U ψ‖ = ‖ψ‖ := by
  have h1 : star U * U = 1 := (Unitary.mem_iff.mp hU).1
  have h2 : ‖U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hi : inner ℂ (U ψ) (U ψ) = inner ℂ ψ ψ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have : (ContinuousLinearMap.adjoint U) (U ψ) = ψ := by
        have := congrArg (fun T : Op Z => T ψ) h1
        simpa [ContinuousLinearMap.star_eq_adjoint] using this
      rw [this]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
    exact_mod_cast hi
  nlinarith [norm_nonneg (U ψ), norm_nonneg ψ, sq_nonneg (‖U ψ‖ - ‖ψ‖), sq_nonneg (‖U ψ‖ + ‖ψ‖)]

omit [DecidableEq Z] in
lemma ev_norm (A : Op Z) (hA : star A = -A) (θ : ℝ) (ψ : EuclideanSpace ℂ Z) :
    ‖ev A θ ψ‖ = ‖ψ‖ := unitary_apply_norm (ev_unitary A hA θ) ψ

omit [DecidableEq Z] in
lemma inner_A_left {A : Op Z} (hA : star A = -A) (x y : EuclideanSpace ℂ Z) :
    inner ℂ (A x) y = - inner ℂ x (A y) := by
  have : inner ℂ (A x) y = inner ℂ x ((ContinuousLinearMap.adjoint A) y) :=
    (ContinuousLinearMap.adjoint_inner_right A x y).symm
  rw [this, ← ContinuousLinearMap.star_eq_adjoint, hA]; simp

omit [DecidableEq Z] in
/-- derivative of the complex quadratic form `θ ↦ ⟨φ_θ, M φ_θ⟩`, `φ_θ = e^{θA}ψ`:
equals `⟨φ_θ, [M,A] φ_θ⟩` when `A` is anti-Hermitian. -/
lemma hasDerivAt_form (M A : Op Z) (hA : star A = -A) (ψ : EuclideanSpace ℂ Z) (t : ℝ) :
    HasDerivAt (fun θ : ℝ => inner ℂ (ev A θ ψ) (M (ev A θ ψ)))
      (inner ℂ (ev A t ψ) (comm M A (ev A t ψ))) t := by
  have h1 := hasDerivAt_ev A ψ t
  let LM : EuclideanSpace ℂ Z →L[ℝ] EuclideanSpace ℂ Z := M.restrictScalars ℝ
  have h2 : HasDerivAt (fun θ : ℝ => M (ev A θ ψ)) (M (A (ev A t ψ))) t :=
    LM.hasFDerivAt.comp_hasDerivAt t h1
  have h3 := HasDerivAt.inner ℂ h1 h2
  convert h3 using 1
  rw [inner_A_left hA]
  simp only [comm, sub_apply, mul_apply_eq_comp, inner_sub_right]
  ring


/-- Taylor upper bound from a one-sided bound on the second derivative. -/
lemma taylor_real (F F1 F2 : ℝ → ℝ) (Λ : ℝ) (hF : ∀ x, HasDerivAt F (F1 x) x)
    (hF1 : ∀ x, HasDerivAt F1 (F2 x) x) (h2 : ∀ x, F2 x ≤ 2 * Λ) (t : ℝ) :
    F t ≤ F 0 + F1 0 * t + Λ * t ^ 2 := by
  set u : ℝ → ℝ := fun x => F1 x - F1 0 - 2 * Λ * x with hu
  have hu' : ∀ x, HasDerivAt u (F2 x - 2 * Λ) x := fun x => by
    have := ((hF1 x).sub_const (F1 0)).sub ((hasDerivAt_id x).const_mul (2 * Λ))
    convert this using 1
    · funext y; simp [hu]
    · ring
  have hanti : Antitone u := by
    apply antitone_of_deriv_nonpos
    · exact fun x => (hu' x).differentiableAt
    · intro x; rw [(hu' x).deriv]; linarith [h2 x]
  have hu0 : u 0 = 0 := by simp [hu]
  set h : ℝ → ℝ := fun x => F x - F 0 - F1 0 * x - Λ * x ^ 2 with hh
  have hh' : ∀ x, HasDerivAt h (u x) x := fun x => by
    have := (((hF x).sub_const (F 0)).sub ((hasDerivAt_id x).const_mul (F1 0))).sub
      ((hasDerivAt_pow 2 x).const_mul Λ)
    convert this using 1
    · funext y; simp [hh]
    · simp [hu]; ring
  have hh0 : h 0 = 0 := by simp [hh]
  have key : h t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have : AntitoneOn h (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact fun x _ => (hh' x).continuousAt.continuousWithinAt
        · exact fun x _ => (hh' x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(hh' x).deriv]
          have := hanti (le_of_lt hx : (0:ℝ) ≤ x)
          linarith
      have := this (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      linarith
    · have : MonotoneOn h (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact fun x _ => (hh' x).continuousAt.continuousWithinAt
        · exact fun x _ => (hh' x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Iic] at hx
          rw [(hh' x).deriv]
          have := hanti (le_of_lt hx : x ≤ 0)
          linarith
      have := this (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
      linarith
  simp only [hh] at key
  linarith


/-! ### The Hamiltonian as an operator, and the centred operator `K = H - m I` -/

section Setting
variable (P : Setting Z)

/-- `H` as a continuous linear operator on `ℂ^Z` -/
noncomputable def Hop : Op Z := Matrix.toEuclideanCLM (n := Z) (𝕜 := ℂ) P.H

lemma Hop_apply (v : EuclideanSpace ℂ Z) : Hop P v = Matrix.toEuclideanLin P.H v := by
  have := LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ) P.H) v
  exact this

/-- `qf H v = Re ⟨v, H v⟩` -/
lemma qf_eq_re (v : EuclideanSpace ℂ Z) : qf P.H v = (inner ℂ v (Hop P v)).re := by
  rw [Hop_apply]; rfl

lemma Hop_b (i : Z) : Hop P (P.b i) = (P.lam i : ℂ) • P.b i := by
  rw [Hop_apply]; exact P.toEuclideanLin_b i

/-- midpoint of the spectrum `m = (E_max + E_0)/2` -/
noncomputable def _root_.ASQCI.Setting.mid [Nontrivial Z] : ℝ := (P.Emax + P.E0) / 2

/-- the centred operator `K = H - m I` -/
noncomputable def Kop [Nontrivial Z] : Op Z := Hop P - (P.mid : ℂ) • (1 : Op Z)

lemma Kop_apply [Nontrivial Z] (v : EuclideanSpace ℂ Z) :
    Kop P v = Hop P v - (P.mid : ℂ) • v := by
  simp [Kop]

lemma comm_Kop [Nontrivial Z] (A : Op Z) : comm (Kop P) A = comm (Hop P) A := by
  unfold comm Kop
  ext v : 1
  simp [sub_mul, mul_sub]

/-- **bilinear bound**: `|⟨x, K y⟩| ≤ (W/2) ‖x‖ ‖y‖`. -/
lemma bil [Nontrivial Z] (x y : EuclideanSpace ℂ Z) :
    ‖inner ℂ x (Kop P y)‖ ≤ (P.width / 2) * (‖x‖ * ‖y‖) := by
  have hsym : (Matrix.toEuclideanLin P.H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr P.herm
  have hb : ∀ i, inner ℂ (P.b i) (Kop P y) = ((P.lam i - P.mid : ℝ) : ℂ) * inner ℂ (P.b i) y := by
    intro i
    rw [Kop_apply, inner_sub_right, inner_smul_right, Hop_apply, ← hsym (P.b i) y,
      P.toEuclideanLin_b, inner_smul_left]
    push_cast
    simp [Complex.conj_ofReal]; ring
  have hlam : ∀ i, |P.lam i - P.mid| ≤ P.width / 2 := by
    intro i
    have h1 := P.lam_le_Emax i
    have h2 := P.E0_le_lam i
    unfold Setting.mid Setting.width
    rw [abs_le]; constructor <;> linarith
  have hexp : inner ℂ x (Kop P y) =
      ∑ i, inner ℂ x (P.b i) * (((P.lam i - P.mid : ℝ) : ℂ) * inner ℂ (P.b i) y) := by
    rw [← OrthonormalBasis.sum_inner_mul_inner P.b x (Kop P y)]
    exact Finset.sum_congr rfl fun i _ => by rw [hb i]
  set a : Z → ℝ := fun i => ‖inner ℂ (P.b i) x‖ with ha
  set c : Z → ℝ := fun i => ‖inner ℂ (P.b i) y‖ with hc
  have h1 : ‖inner ℂ x (Kop P y)‖ ≤ (P.width / 2) * ∑ i, a i * c i := by
    rw [hexp, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← norm_inner_symm (P.b i) x]
    have := hlam i
    have h3 : 0 ≤ ‖inner ℂ x (P.b i)‖ := norm_nonneg _
    have h4 : 0 ≤ ‖inner ℂ (P.b i) y‖ := norm_nonneg _
    simp only [ha, hc]
    rw [norm_inner_symm]
    nlinarith [mul_nonneg h3 h4, mul_le_mul_of_nonneg_right this (mul_nonneg h3 h4)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c
  have hax : ∑ i, a i ^ 2 = ‖x‖ ^ 2 := sum_sq_inner P.b x
  have hcy : ∑ i, c i ^ 2 = ‖y‖ ^ 2 := sum_sq_inner P.b y
  rw [hax, hcy] at hcs
  have hS : ∑ i, a i * c i ≤ ‖x‖ * ‖y‖ := by
    have hS0 : 0 ≤ ∑ i, a i * c i := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    by_contra hcon
    push Not at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hW : 0 ≤ P.width / 2 := by have := P.width_pos; linarith
  nlinarith [mul_le_mul_of_nonneg_left hS hW]

end Setting

omit [DecidableEq Z] in
lemma hasDerivAt_re {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun t => (g t).re) g'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  exact this

/-- the energy gradient `g_A = ⟨ψ|[H,A]|ψ⟩` (real part; the imaginary part vanishes, `gradC_im`) -/
noncomputable def gradC (P : Setting Z) (A : Op Z) (ψ : EuclideanSpace ℂ Z) : ℂ :=
  inner ℂ ψ (comm (Hop P) A ψ)

/-- real value of the gradient `g_A` -/
noncomputable def grad (P : Setting Z) (A : Op Z) (ψ : EuclideanSpace ℂ Z) : ℝ :=
  (gradC P A ψ).re

section Taylor
variable (P : Setting Z)

omit [DecidableEq Z] in
lemma ev_zero (A : Op Z) : ev A 0 = 1 := by
  have : (0:ℝ) • A = 0 := zero_smul ℝ A
  rw [ev, this, NormedSpace.exp_zero]

lemma comm2_bound [Nontrivial Z] {A : Op Z} (hA : star A = -A) (hA1 : ‖A‖ ≤ 1)
    (φ : EuclideanSpace ℂ Z) (hφ : ‖φ‖ = 1) :
    (inner ℂ φ (comm (comm (Kop P) A) A φ)).re ≤ 2 * P.width := by
  have hAφ : ‖A φ‖ ≤ 1 := by
    have := A.le_opNorm φ; rw [hφ] at this; linarith
  have hAAφ : ‖A (A φ)‖ ≤ 1 := by
    have := A.le_opNorm (A φ); nlinarith [norm_nonneg (A φ), norm_nonneg A]
  have e : inner ℂ φ (comm (comm (Kop P) A) A φ) =
      inner ℂ φ (Kop P (A (A φ))) + 2 * inner ℂ (A φ) (Kop P (A φ))
        + inner ℂ (A (A φ)) (Kop P φ) := by
    have h1 : ∀ z, inner ℂ φ (A z) = - inner ℂ (A φ) z := fun z => by
      rw [inner_A_left hA]; ring
    have h2 : inner ℂ (A (A φ)) (Kop P φ) = - inner ℂ (A φ) (A (Kop P φ)) := inner_A_left hA _ _
    simp only [comm, sub_apply, mul_apply_eq_comp, map_sub, inner_sub_right]
    rw [h1 (Kop P (A φ)), h1 (A (Kop P φ)), h2]
    ring
  have hW := P.width_pos
  have b1 := bil P φ (A (A φ))
  have b2 := bil P (A φ) (A φ)
  have b3 := bil P (A (A φ)) φ
  rw [e]
  refine (Complex.re_le_norm _).trans ?_
  have n1 := norm_add_le (inner ℂ φ (Kop P (A (A φ))) + 2 * inner ℂ (A φ) (Kop P (A φ)))
    (inner ℂ (A (A φ)) (Kop P φ))
  have n0 := norm_add_le (inner ℂ φ (Kop P (A (A φ)))) (2 * inner ℂ (A φ) (Kop P (A φ)))
  rw [norm_mul] at n0
  have n2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [n2] at n0
  rw [hφ] at b1 b3
  have m1 : ‖A φ‖ * ‖A φ‖ ≤ 1 := by nlinarith [norm_nonneg (A φ)]
  nlinarith [mul_nonneg hW.le (sub_nonneg.2 hAAφ), mul_nonneg hW.le (sub_nonneg.2 m1)]



/-- `Re ⟨φ, H φ⟩` in terms of the centred form: `qf H φ = Re⟨φ,Kφ⟩ + m ‖φ‖²` -/
lemma qf_eq_K [Nontrivial Z] (v : EuclideanSpace ℂ Z) :
    qf P.H v = (inner ℂ v (Kop P v)).re + P.mid * ‖v‖ ^ 2 := by
  rw [qf_eq_re]
  have : Hop P v = Kop P v + (P.mid : ℂ) • v := by rw [Kop_apply]; abel
  rw [this, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.add_re]
  left
  rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _

/-- **eqn:adapt-gradient** (paper): `d/dθ ⟨ψ|e^{-θA} H e^{θA}|ψ⟩ |_{θ=0} = ⟨ψ|[H,A]|ψ⟩`,
in the form `⟨e^{θA}ψ, H e^{θA}ψ⟩ = qf H (e^{θA}ψ)` (see `paper_form` for the `e^{-θA} H e^{θA}`
form). -/
theorem hasDerivAt_energy [Nontrivial Z] {A : Op Z} (hA : star A = -A) (ψ : EuclideanSpace ℂ Z) :
    HasDerivAt (fun θ : ℝ => qf P.H (ev A θ ψ)) (grad P A ψ) 0 := by
  have hF := hasDerivAt_re (hasDerivAt_form (Kop P) A hA ψ 0)
  have hF' := hF.add_const (P.mid * ‖ψ‖ ^ 2)
  have e : (fun θ : ℝ => qf P.H (ev A θ ψ)) =
      fun θ : ℝ => (inner ℂ (ev A θ ψ) (Kop P (ev A θ ψ))).re + P.mid * ‖ψ‖ ^ 2 := by
    funext θ; rw [qf_eq_K, ev_norm A hA]
  rw [e]
  convert hF' using 1
  simp [grad, gradC, ev_zero, comm_Kop]

omit [DecidableEq Z] in
lemma ev_neg_eq_star (A : Op Z) (hA : star A = -A) (θ : ℝ) : ev A (-θ) = star (ev A θ) := by
  unfold ev
  rw [NormedSpace.star_exp]
  congr 1
  have e : ∀ (r : ℝ) (T : Op Z), r • T = (r : ℂ) • T := fun r T => (Complex.coe_smul r T).symm
  rw [e, e, star_smul, hA]
  simp [smul_neg]

/-- the paper's literal form `⟨ψ|e^{-θA} H e^{θA}|ψ⟩ = ⟨e^{θA}ψ, H e^{θA}ψ⟩` -/
lemma paper_form (A : Op Z) (hA : star A = -A) (θ : ℝ) (ψ : EuclideanSpace ℂ Z) :
    inner ℂ ψ ((ev A (-θ) * Hop P * ev A θ) ψ) = inner ℂ (ev A θ ψ) (Hop P (ev A θ ψ)) := by
  rw [ev_neg_eq_star A hA, ContinuousLinearMap.star_eq_adjoint]
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_right]

lemma gradC_im [Nontrivial Z] {A : Op Z} (hA : star A = -A) (ψ : EuclideanSpace ℂ Z) :
    (gradC P A ψ).im = 0 := by
  have hsym : (Matrix.toEuclideanLin P.H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr P.herm
  have hs : ∀ x y : EuclideanSpace ℂ Z, inner ℂ (Hop P x) y = inner ℂ x (Hop P y) := fun x y => by
    rw [Hop_apply, Hop_apply]; exact hsym x y
  rw [← Complex.conj_eq_iff_im]
  unfold gradC
  rw [inner_conj_symm]
  simp only [comm, sub_apply, mul_apply_eq_comp,
    inner_sub_left, inner_sub_right]
  rw [hs, inner_A_left hA, inner_A_left hA, hs]
  ring

/-- **Second-order bound (Lemma 1, proof)**: for `‖A‖ ≤ 1`, `A† = -A`, unit `ψ`, `Λ ≥ W`:
`⟨e^{θA}ψ, H e^{θA}ψ⟩ ≤ ⟨ψ,Hψ⟩ + g θ + Λ θ²`. -/
theorem taylor_energy [Nontrivial Z] {A : Op Z} (hA : star A = -A) (hA1 : ‖A‖ ≤ 1)
    {ψ : EuclideanSpace ℂ Z} (hψ : ‖ψ‖ = 1) {Λ : ℝ} (hΛ : P.width ≤ Λ) (t : ℝ) :
    qf P.H (ev A t ψ) ≤ qf P.H ψ + grad P A ψ * t + Λ * t ^ 2 := by
  set Fn : ℝ → ℝ := fun θ => (inner ℂ (ev A θ ψ) (Kop P (ev A θ ψ))).re with hFn
  set F1 : ℝ → ℝ := fun θ => (inner ℂ (ev A θ ψ) (comm (Kop P) A (ev A θ ψ))).re with hF1d
  set F2 : ℝ → ℝ := fun θ => (inner ℂ (ev A θ ψ) (comm (comm (Kop P) A) A (ev A θ ψ))).re
    with hF2d
  have hF : ∀ x, HasDerivAt Fn (F1 x) x := fun x => hasDerivAt_re (hasDerivAt_form (Kop P) A hA ψ x)
  have hF1 : ∀ x, HasDerivAt F1 (F2 x) x := fun x =>
    hasDerivAt_re (hasDerivAt_form (comm (Kop P) A) A hA ψ x)
  have h2 : ∀ x, F2 x ≤ 2 * Λ := fun x => by
    have := comm2_bound P hA hA1 (ev A x ψ) (by rw [ev_norm A hA, hψ])
    linarith
  have key := taylor_real Fn F1 F2 Λ hF hF1 h2 t
  have hq : ∀ θ, qf P.H (ev A θ ψ) = Fn θ + P.mid := fun θ => by
    rw [qf_eq_K, ev_norm A hA, hψ]; simp [hFn]
  have h0 : ev A 0 ψ = ψ := by rw [ev_zero]; rfl
  have F10 : F1 0 = grad P A ψ := by simp [hF1d, grad, gradC, ev_zero, comm_Kop]
  have hq0 : qf P.H ψ = Fn 0 + P.mid := by have := hq 0; rwa [h0] at this
  rw [hq t, hq0, ← F10]
  linarith

end Taylor

/-! ### Algorithm 2 (ADAPT) -/

section Algorithm
variable (P : Setting Z)

/-- circuit energy `E(C) = ⟨0|C† H C|0⟩`, `ψ0 = |0⟩`. -/
noncomputable def Ecirc (ψ0 : EuclideanSpace ℂ Z) (C : Op Z) : ℝ := qf P.H (C ψ0)

/-- **One iteration of Algorithm 2** (lines `C_j ← C_{j-1}; if g_j ≠ 0 then optimise ...`):
given the previous circuit `C = C_{j-1}`, the selected generator `A = A_j` and the *optimiser's
output* `Copt` (the circuit returned by "Optimize energy `E` for `e^{θ A_j} C_{j-1}`"; it is an
arbitrary circuit here, so the optimiser is NOT assumed to do anything), return `C_j`:
* `g_j = 0`: `C_j = C_{j-1}`;
* `g_j ≠ 0` and `E(Copt) > E(C) - g_j²/(4Λ)`: safeguard `C_j = e^{-g_j A_j/(2Λ)} C`;
* otherwise `C_j = Copt`. -/
noncomputable def step (Λ : ℝ) (ψ0 : EuclideanSpace ℂ Z) (C A Copt : Op Z) : Op Z :=
  if grad P A (C ψ0) ≠ 0 then
    (if Ecirc P ψ0 Copt > Ecirc P ψ0 C - (grad P A (C ψ0)) ^ 2 / (4 * Λ)
      then ev A (-(grad P A (C ψ0)) / (2 * Λ)) * C else Copt)
  else C

lemma step_decrease [Nontrivial Z] {Λ : ℝ} (hΛ : P.width ≤ Λ) {ψ0 : EuclideanSpace ℂ Z}
    (hψ0 : ‖ψ0‖ = 1) {C A Copt : Op Z} (hC : C ∈ unitary (Op Z))
    (hA : star A = -A) (hA1 : ‖A‖ ≤ 1) :
    Ecirc P ψ0 (step P Λ ψ0 C A Copt) ≤ Ecirc P ψ0 C - (grad P A (C ψ0)) ^ 2 / (4 * Λ) := by
  have hΛpos : 0 < Λ := lt_of_lt_of_le P.width_pos hΛ
  unfold step
  by_cases hg : grad P A (C ψ0) ≠ 0
  · rw [ite_eq_left hg]
    by_cases hE : Ecirc P ψ0 Copt > Ecirc P ψ0 C - (grad P A (C ψ0)) ^ 2 / (4 * Λ)
    · rw [ite_eq_left hE]
      have hCψ : ‖C ψ0‖ = 1 := by rw [unitary_apply_norm hC, hψ0]
      have := taylor_energy P hA hA1 hCψ hΛ (-(grad P A (C ψ0)) / (2 * Λ))
      unfold Ecirc
      have e : (ev A (-(grad P A (C ψ0)) / (2 * Λ)) * C) ψ0 =
          ev A (-(grad P A (C ψ0)) / (2 * Λ)) (C ψ0) := rfl
      rw [e]
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    · rw [ite_eq_right hE]; exact not_lt.mp hE
  · rw [ite_eq_right hg]
    have : grad P A (C ψ0) = 0 := not_not.mp hg
    rw [this]; simp

end Algorithm

section RunSec

/-- **A run of Algorithm 2 for `p` iterations.**  Data: circuits `C 0, …, C p` (`C 0` prepares
`|ψ_0⟩`), the generator `A j` chosen at iteration `j` (`1 ≤ j ≤ p`) and the optimiser's output
`Copt j` at iteration `j`.  Hypotheses (all explicit):
* the pool consists of anti-Hermitian generators with `‖A‖ ≤ 1` (eqn:operator-pool-assumption;
  "symmetry-preserving" is built in: operators act on the sector space `ℂ^Z`);
* `Λ ≥ W` (eqn:lambda-definition); `‖ψ0‖ = 1`; `C 0` is unitary;
* `A j` maximises `|g_A| = |⟨ψ|[H,A]|ψ⟩|` over the pool, `ψ = C_{j-1}|0⟩`;
* the optimiser returns a *circuit*, i.e. a unitary (no other property assumed);
* `C j = step (C (j-1)) (A j) (Copt j)`. -/
structure Run [Nontrivial Z] (P : Setting Z) (pool : Finset (Op Z)) (Λ : ℝ)
    (ψ0 : EuclideanSpace ℂ Z) (p : ℕ) where
  C : ℕ → Op Z
  A : ℕ → Op Z
  Copt : ℕ → Op Z
  pool_antiherm : ∀ B ∈ pool, star B = -B
  pool_norm : ∀ B ∈ pool, ‖B‖ ≤ 1
  Λ_ge : P.width ≤ Λ
  ψ0_unit : ‖ψ0‖ = 1
  C0_unitary : C 0 ∈ unitary (Op Z)
  A_mem : ∀ j, j < p → A (j + 1) ∈ pool
  A_argmax : ∀ j, j < p → ∀ B ∈ pool,
    |grad P B (C j ψ0)| ≤ |grad P (A (j + 1)) (C j ψ0)|
  Copt_unitary : ∀ j, j < p → Copt (j + 1) ∈ unitary (Op Z)
  C_succ : ∀ j, j < p → C (j + 1) = step P Λ ψ0 (C j) (A (j + 1)) (Copt (j + 1))

namespace Run
variable [Nontrivial Z] {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ}
  {ψ0 : EuclideanSpace ℂ Z} {p : ℕ} (R : Run P pool Λ ψ0 p)

/-- `R.g j` is the gradient of the generator `A (j+1)` at `ψ_j = C_j ψ0` (0-based; the paper's `g_{j+1}`
is evaluated at `ψ_j`, i.e. the paper's index is shifted by one relative to this code). -/
noncomputable def g (j : ℕ) : ℝ := grad P (R.A (j + 1)) (R.C j ψ0)

include R in
lemma Λ_pos : 0 < Λ := lt_of_lt_of_le P.width_pos R.Λ_ge

omit [Nontrivial Z] in
lemma step_unitary_aux {C A Copt : Op Z} (hC : C ∈ unitary (Op Z)) (hA : star A = -A)
    (hCo : Copt ∈ unitary (Op Z)) :
    step P Λ ψ0 C A Copt ∈ unitary (Op Z) := by
  unfold step
  split_ifs
  · exact Submonoid.mul_mem _ (ev_unitary A hA _) hC
  · exact hCo
  · exact hC

/-- every circuit `C_j` is unitary, hence `|ψ_j⟩ = C_j|0⟩` is a unit vector (in the sector) -/
theorem C_unitary : ∀ j, j ≤ p → R.C j ∈ unitary (Op Z) := by
  intro j
  induction j with
  | zero => intro _; exact R.C0_unitary
  | succ n ih =>
    intro hn
    rw [R.C_succ n (by omega)]
    exact step_unitary_aux (ih (by omega)) (R.pool_antiherm _ (R.A_mem n (by omega)))
      (R.Copt_unitary n (by omega))

theorem state_unit {j : ℕ} (hj : j ≤ p) : ‖R.C j ψ0‖ = 1 := by
  rw [unitary_apply_norm (R.C_unitary j hj), R.ψ0_unit]

/-- **One-step energy decrease** (Lemma 1, first inequality):
`E_j^circ ≤ E_{j-1}^circ - g_j²/(4Λ)`, for every iteration `j = 1..p`. -/
theorem energy_decrease {j : ℕ} (hj : j < p) :
    Ecirc P ψ0 (R.C (j + 1)) ≤ Ecirc P ψ0 (R.C j) - (R.g j) ^ 2 / (4 * Λ) := by
  rw [R.C_succ j hj]
  exact step_decrease P R.Λ_ge R.ψ0_unit (R.C_unitary j hj.le)
    (R.pool_antiherm _ (R.A_mem j hj)) (R.pool_norm _ (R.A_mem j hj))

/-- energies are non-increasing along the run -/
theorem energy_antitone {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ p) :
    Ecirc P ψ0 (R.C k) ≤ Ecirc P ψ0 (R.C j) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hjn ih =>
    have h1 := R.energy_decrease (j := n) (by omega)
    have h2 : 0 ≤ (R.g n) ^ 2 / (4 * Λ) := by have := R.Λ_pos; positivity
    linarith [ih (by omega)]

/-- variational bound: `E_0 ≤ E_j^circ` -/
theorem E0_le_energy {j : ℕ} (hj : j ≤ p) : P.E0 ≤ Ecirc P ψ0 (R.C j) := by
  have := (P.rayleigh_bounds (R.C j ψ0)).1
  rw [R.state_unit hj] at this
  unfold Ecirc; linarith

/-- **pool condition** (eqn:adapt-pool-condition) along the run, with constant `κ`, requiring `0 < κ ≤ 1`
and, for every `j < p`, some `B` in the pool with
`|⟨ψ_j|[H,B]|ψ_j⟩|² ≥ 4κ ‖(H - E_j^circ)|ψ_j⟩‖²`, where `ψ_j = C_j ψ0` (0-based, as in the code; the
paper states the condition at `ψ_{j-1}` for iteration `j`). -/
def PoolCondition (κ : ℝ) : Prop :=
  0 < κ ∧ κ ≤ 1 ∧ ∀ j, j < p → ∃ B ∈ pool,
    4 * κ * ‖Hop P (R.C j ψ0) - (Ecirc P ψ0 (R.C j) : ℂ) • R.C j ψ0‖ ^ 2
      ≤ |grad P B (R.C j ψ0)| ^ 2

/-- under the pool condition the selected generator realises the max, and for `j < p`
`(κ/Λ) ‖(H - E_j^circ)|ψ_j⟩‖² ≤ (R.g j)²/(4Λ) ≤ E_j^circ - E_{j+1}^circ`
(eqn:adapt-energy-decrease). Indices are 0-based: the paper's statement for iteration `j+1` is the
statement here at `j`. -/
theorem decrease_residual {κ : ℝ} (hκ : R.PoolCondition κ) {j : ℕ} (hj : j < p) :
    (κ / Λ) * ‖Hop P (R.C j ψ0) - (Ecirc P ψ0 (R.C j) : ℂ) • R.C j ψ0‖ ^ 2
      ≤ (R.g j) ^ 2 / (4 * Λ) ∧
    (R.g j) ^ 2 / (4 * Λ) ≤ Ecirc P ψ0 (R.C j) - Ecirc P ψ0 (R.C (j + 1)) := by
  obtain ⟨hκ0, hκ1, hB⟩ := hκ
  obtain ⟨B, hBm, hBb⟩ := hB j hj
  have hmax := R.A_argmax j hj B hBm
  have hΛ := R.Λ_pos
  refine ⟨?_, by linarith [R.energy_decrease hj]⟩
  have h1 : 4 * κ * ‖Hop P (R.C j ψ0) - (Ecirc P ψ0 (R.C j) : ℂ) • R.C j ψ0‖ ^ 2 ≤ (R.g j) ^ 2 := by
    have : |grad P B (R.C j ψ0)| ^ 2 ≤ |R.g j| ^ 2 := by
      apply pow_le_pow_left₀ (abs_nonneg _) hmax
    rw [sq_abs (R.g j)] at this
    exact hBb.trans this
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hΛ (by positivity)]
  nlinarith

end Run
end RunSec

section Witness
variable [Nontrivial Z] (P : Setting Z)

/-- **Non-vacuity**: a run exists (trivial pool `{0}`, `C_j = 1`, for any number of iterations);
this only shows the hypotheses of `Run` are jointly satisfiable. -/
theorem exists_run (p : ℕ) :
    ∃ (ψ0 : EuclideanSpace ℂ Z) (_R : Run P {0} P.width ψ0 p), ‖ψ0‖ = 1 := by
  refine ⟨P.g, ?_, P.norm_g⟩
  have hg0 : ∀ ψ : EuclideanSpace ℂ Z, grad P (0 : Op Z) ψ = 0 := by
    intro ψ; simp [grad, gradC, comm]
  exact
    { C := fun _ => 1, A := fun _ => 0, Copt := fun _ => 1
      pool_antiherm := by intro B hB; rw [Finset.mem_singleton] at hB; subst hB; exact (star_zero (Op Z)).trans neg_zero.symm
      pool_norm := by intro B hB; rw [Finset.mem_singleton] at hB; subst hB; simp
      Λ_ge := le_rfl
      ψ0_unit := P.norm_g
      C0_unitary := Submonoid.one_mem _
      A_mem := fun _ _ => Finset.mem_singleton_self _
      A_argmax := by
        intro j _ B hB
        rw [Finset.mem_singleton] at hB; subst hB; exact le_rfl
      Copt_unitary := fun _ _ => Submonoid.one_mem _
      C_succ := by
        intro j _
        simp [step, hg0] }

end Witness

end Adapt
end ASQCI
