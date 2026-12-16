import Mathlib
import ASQCI.Sampling.Shots
import ASQCI.Convergence.Theorem1
import ASQCI.Core.Bridge

open MeasureTheory Finset Filter

/-!
# Theorem 1: almost-sure convergence

The infinite run is the product probability measure `runMeasure M N` on `ℕ → (Fin N → Option Z)`
(independent shots, `N` per circuit).  The ASQCI error `X_p = E_p - E0` is nonnegative, antitone in `p`
(`retained_mono`) and has expectation tending to `0` by `Theorem1.theorem1_bigO`; Markov's inequality
then gives `X_p → 0` almost surely (`almost_sure_convergence`).
-/

namespace ASQCI
namespace Theorem1Ae
open Shots

instance instMeasurableSpaceOption {Z : Type*} : MeasurableSpace (Option Z) := ⊤
instance instDiscreteMeasurableSpaceOption {Z : Type*} : DiscreteMeasurableSpace (Option Z) := ⟨fun _ => trivial⟩

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Law of the `N` raw shots of circuit `j` -/
noncomputable def shotMeasure (M : ShotModel Z ℕ) (N : ℕ) (j : ℕ) : Measure (Fin N → Option Z) :=
  Measure.sum fun x : Fin N → Option Z => ENNReal.ofReal (∏ i, M.P j (x i)) • Measure.dirac x

lemma shotMeasure_singleton (M : ShotModel Z ℕ) (N j : ℕ) (x : Fin N → Option Z) :
    shotMeasure M N j {x} = ENNReal.ofReal (∏ i, M.P j (x i)) := by
  unfold shotMeasure
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  simp [Measure.dirac_apply', Set.indicator]

/-- Truncation of an infinite shot model to circuits `0..p-1`. -/
def trunc (M : ShotModel Z ℕ) (p : ℕ) : ShotModel Z (Fin p) where
  P i := M.P i.val
  nonneg i := M.nonneg i.val
  sum_one i := M.sum_one i.val

omit [DecidableEq Z] in
lemma sum_pow (g : Option Z → ℝ) (N : ℕ) :
    ∑ a : Fin N → Option Z, ∏ i, g (a i) = (∑ o, g o) ^ N := by
  have := Finset.prod_univ_sum (fun (_ : Fin N) => (univ : Finset (Option Z))) (fun _ o => g o)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp

omit [DecidableEq Z] in
lemma shotMeasure_univ (M : ShotModel Z ℕ) (N j : ℕ) : shotMeasure M N j Set.univ = 1 := by
  unfold shotMeasure
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.prod_nonneg fun i _ => M.nonneg _ _),
    sum_pow (M.P j) N, M.sum_one j]
  simp

instance (M : ShotModel Z ℕ) (N j : ℕ) : IsProbabilityMeasure (shotMeasure M N j) :=
  ⟨shotMeasure_univ M N j⟩


/-- The infinite run: independent shots, `N` per circuit, circuits `0,1,2,...`. -/
noncomputable def runMeasure (M : ShotModel Z ℕ) (N : ℕ) : Measure (ℕ → Fin N → Option Z) :=
  Measure.infinitePi (shotMeasure M N)

instance (M : ShotModel Z ℕ) (N : ℕ) : IsProbabilityMeasure (runMeasure M N) := by
  unfold runMeasure; infer_instance

/-- Outcomes of the first `p` circuits. -/
def restrictRun {N : ℕ} (p : ℕ) (ω : ℕ → Fin N → Option Z) : Omega Z (fun _ : Fin p => N) :=
  fun i => ω i.val

omit [Fintype Z] [DecidableEq Z] in
lemma measurable_restrictRun (N p : ℕ) : Measurable (restrictRun (Z := Z) (N := N) p) := by
  unfold restrictRun
  exact measurable_pi_iff.2 (fun i => measurable_pi_apply _)

lemma cyl (M : ShotModel Z ℕ) (N p : ℕ) [Nonempty Z] (y : Omega Z (fun _ : Fin p => N)) :
    runMeasure M N (restrictRun p ⁻¹' {y}) = ENNReal.ofReal (weight (trunc M p) (fun _ => N) y) := by
  classical
  let y' : ℕ → Fin N → Option Z := fun j => if h : j < p then y ⟨j, h⟩ else fun _ => none
  have hset : restrictRun p ⁻¹' {y} = Set.pi (↑(Finset.range p)) (fun j => {y' j}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h j hj
      simp only [y', dite_eq_left hj]
      rw [← h]; rfl
    · intro h
      funext i
      have := h i.val i.2
      simp only [y', dite_eq_left i.2] at this
      exact this
  rw [hset]
  unfold runMeasure
  rw [Measure.infinitePi_pi _ (fun j _ => MeasurableSet.singleton _)]
  simp only [shotMeasure_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => Finset.prod_nonneg fun i _ => M.nonneg _ _)]
  congr 1
  unfold weight
  rw [Finset.prod_range (fun j => ∏ i, M.P j (y' j i))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp [y', trunc, j.2]


omit [Fintype Z] [DecidableEq Z] in
lemma weight_nonneg (M : ShotModel Z ℕ) (N p : ℕ) (y : Omega Z (fun _ : Fin p => N)) :
    0 ≤ weight (trunc M p) (fun _ => N) y :=
  Finset.prod_nonneg fun _j _ => Finset.prod_nonneg fun _i _ => M.nonneg _ _

/-- expectations over the infinite run of functions of the first `p` circuits' shots equal the
finite sums of the `Shots` model. -/
lemma integral_restrictRun (M : ShotModel Z ℕ) (N p : ℕ) [Nonempty Z]
    (f : Omega Z (fun _ : Fin p => N) → ℝ) :
    ∫ ω, f (restrictRun p ω) ∂runMeasure M N = expect (trunc M p) (fun _ => N) f := by
  have hm : Measurable f := Measurable.of_discrete
  rw [← integral_map (measurable_restrictRun N p).aemeasurable hm.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  unfold Shots.expect
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [smul_eq_mul]
  congr 1
  rw [measureReal_def, Measure.map_apply (measurable_restrictRun N p) (MeasurableSet.singleton y),
    cyl, ENNReal.toReal_ofReal (weight_nonneg M N p y)]


lemma retained_mono (S0 : Finset Z) {N : ℕ} (p : ℕ) (ω : ℕ → Fin N → Option Z) :
    retained S0 (restrictRun p ω) ⊆ retained S0 (restrictRun (p + 1) ω) := by
  intro z hz
  unfold retained at hz ⊢
  simp only [mem_union, mem_filter, mem_univ, true_and] at hz ⊢
  rcases hz with h | ⟨j, i, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨j.val, by omega⟩, i, h⟩

open Adapt in
/-- **Theorem 1, almost-sure convergence.**  One infinite run: independent raw shots, `N ≥ 1` per
circuit (`runMeasure`, product probability measure on `ℕ → (Fin N → Option Z)`); `E_p` is the energy
of the pooled configuration set after circuits `1..p` (`ES H (retained S0 ·)`).  Under the hypotheses
of the expected-error bound, `E_p → E_0` almost surely. -/
theorem almost_sure_convergence
    [Nontrivial Z] {P : Setting Z} {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z}
    (R : ∀ p : ℕ, Run P pool Λ ψ0 p) {κ : ℝ} (hκ : ∀ p, (R p).PoolCondition κ)
    (Einit : ℝ) (hEinit : ∀ p, Ecirc P ψ0 ((R p).C 0) = Einit) (hlt : Einit < P.E1)
    (M : ShotModel Z ℕ) (N : ℕ) (hN : 1 ≤ N)
    (S0 : Finset Z) (hS0 : S0.Nonempty)
    (F : ℕ → ℝ) (Fmin : ℝ) (hFmin : 0 < Fmin) (hF : ∀ j, 1 ≤ j → Fmin ≤ F j)
    (hq : ∀ (p : ℕ) (i : Fin p) (z : Z),
      F (i.val + 1) * ‖((R p).C (i.val + 1) ψ0) z‖ ^ 2 ≤ q M i.val z) :
    ∀ᵐ ω ∂(runMeasure M N),
      Tendsto (fun p : ℕ => ES P.H (retained S0 (restrictRun p ω))) atTop (nhds P.E0) := by
  classical
  have : Nonempty Z := ⟨hS0.choose⟩
  set μ := runMeasure M N with hμ
  set X : ℕ → (ℕ → Fin N → Option Z) → ℝ :=
    fun p ω => ES P.H (retained S0 (restrictRun p ω)) - P.E0 with hX
  have hX0 : ∀ p ω, 0 ≤ X p ω := fun p ω =>
    sub_nonneg.mpr (P.E0_le_ES (hS0.mono (Shots.subset_retained S0 _)))
  have hXanti : ∀ ω, Antitone (fun p => X p ω) := fun ω =>
    antitone_nat_of_succ_le fun p => by
      simp only [hX]
      have := ES_anti P.herm (hS0.mono (Shots.subset_retained S0 (restrictRun p ω)))
        (retained_mono S0 p ω)
      linarith
  have hXmeas : ∀ p, Measurable (X p) := fun p => by
    have : X p = (fun y : Omega Z (fun _ : Fin p => N) => ES P.H (retained S0 y) - P.E0) ∘
        restrictRun p := rfl
    rw [this]
    exact Measurable.of_discrete.comp (measurable_restrictRun N p)
  have hXint : ∀ p, ∫ ω, X p ω ∂μ = Shots.expect (trunc M p) (fun _ => N)
      (fun y => ES P.H (retained S0 y) - P.E0) := fun p =>
    integral_restrictRun M N p (fun y => ES P.H (retained S0 y) - P.E0)
  have hXbdd : ∀ p ω, X p ω ≤ P.Emax - P.E0 := fun p ω => by
    simp only [hX]
    have := (P.E0_le_ES (hS0.mono (Shots.subset_retained S0 (restrictRun p ω))))
    have h2 := (P.ES_bounds (hS0.mono (Shots.subset_retained S0 (restrictRun p ω)))).2
    linarith
  have hXI : ∀ p, Integrable (X p) μ := fun p =>
    Integrable.of_bound (hXmeas p).aestronglyMeasurable (P.Emax - P.E0)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hX0 p ω)]; exact hXbdd p ω)
  -- expectation tends to zero
  have hEto : Tendsto (fun p => ∫ ω, X p ω ∂μ) atTop (nhds 0) := by
    have hbig := Theorem1.theorem1_bigO R hκ Einit hEinit hlt (fun p => trunc M p) N hN S0 hS0
      F Fmin hFmin hF (fun p i z => hq p i z)
    have hc : 0 < κ * (P.E1 - Einit) / (2 * Λ) := by
      have := (R 0).Λ_pos
      have := (hκ 0).1
      have : 0 < P.E1 - Einit := by linarith
      positivity
    have hg : Tendsto (fun p : ℕ => Real.exp (-(κ * (P.E1 - Einit) / (2 * Λ) * p)) + 1 / (p : ℝ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun p : ℕ => Real.exp (-(κ * (P.E1 - Einit) / (2 * Λ) * p))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
      simpa using h1.add tendsto_one_div_atTop_nhds_zero_nat
    have := hbig.trans_tendsto hg
    refine this.congr (fun p => ?_)
    exact (hXint p).symm
  -- Markov: no positive level is held forever
  have hnull : ∀ ε : ℝ, 0 < ε → μ {ω | ∀ p, ε ≤ X p ω} = 0 := by
    intro ε hε
    have hle : ∀ p, ε * μ.real {ω | ∀ p, ε ≤ X p ω} ≤ ∫ ω, X p ω ∂μ := fun p => by
      calc ε * μ.real {ω | ∀ p, ε ≤ X p ω} ≤ ε * μ.real {ω | ε ≤ X p ω} :=
            mul_le_mul_of_nonneg_left (measureReal_mono (fun ω h => h p)) hε.le
        _ ≤ _ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hX0 p)) (hXI p) ε
    have := ge_of_tendsto' hEto hle
    have h0 : μ.real {ω | ∀ p, ε ≤ X p ω} = 0 := by
      have h1 : 0 ≤ μ.real {ω | ∀ p, ε ≤ X p ω} := measureReal_nonneg
      by_contra hne
      have : 0 < μ.real {ω | ∀ p, ε ≤ X p ω} := lt_of_le_of_ne h1 (Ne.symm hne)
      nlinarith
    exact (measureReal_eq_zero_iff).1 h0
  have hae : ∀ᵐ ω ∂μ, ∀ n : ℕ, ¬ (∀ p, (1 : ℝ) / (n + 1) ≤ X p ω) := by
    rw [ae_all_iff]
    intro n
    exact measure_eq_zero_iff_ae_notMem.1 (hnull _ (by positivity))
  filter_upwards [hae] with ω hω
  rw [← tendsto_sub_nhds_zero_iff]
  show Tendsto (fun p => X p ω) atTop (nhds 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have := hω n
  push Not at this
  obtain ⟨p0, hp0⟩ := this
  refine ⟨p0, fun p hp => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hX0 p ω)]
  exact lt_of_le_of_lt (hXanti ω hp) (hp0.trans hn)

end Theorem1Ae
end ASQCI
