import Mathlib
import ASQCI.H2.Wired

/-!
# H2 chain: support of the reference ground state (Appendix C.2)

The support hypothesis of the pooling threshold is automatic once the squared amplitudes on the
embedded paired configurations are the product weights.  Re-states the pooling threshold without it.
-/

open Real ASQCI.H2Pair ASQCI.H2Pert ASQCI.H2Alloc ASQCI.H2Adv ASQCI.H2Group ASQCI.H2Sel ASQCI.H2Opt

namespace ASQCI
namespace H2Support

/-- Support hypothesis is automatic: a unit vector whose squared amplitudes on the embedded paired
configurations are the product weights `mu q` (total mass 1) vanishes off the range of `zc`. -/
lemma supp_of_mass {m : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (q : ℝ)
    (g : EuclideanSpace ℂ Z) (hg : ‖g‖ = 1) (zc : (Fin m → Bool) → Z) (hzc : Function.Injective zc)
    (hmu : ∀ x, ‖g (zc x)‖ ^ 2 = mu q x) : ∀ z, z ∉ Set.range zc → g z = 0 := by
  intro z hz
  have hsum : ∑ z, ‖g z‖ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq g
    rw [hg] at this
    simpa using this.symm
  have hrange : ∑ z ∈ Finset.univ.image zc, ‖g z‖ ^ 2 = 1 := by
    rw [Finset.sum_image (fun a _ b _ h => hzc h)]
    simp_rw [hmu]; exact sum_mu q m
  have hsub : Finset.univ.image zc ⊆ Finset.univ := Finset.subset_univ _
  have hrest := Finset.sum_sdiff hsub (f := fun z => ‖g z‖ ^ 2)
  have h0 : ∑ z ∈ Finset.univ \ Finset.univ.image zc, ‖g z‖ ^ 2 = 0 := by linarith
  have hz' : z ∈ Finset.univ \ Finset.univ.image zc := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
    intro x hx; exact hz ⟨x, hx⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 z hz'
  simpa using this

theorem pooling_threshold_nosupp {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hg : 1 / 200 < thg EB EA J) (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε →
        ∀ {X : Type} (εl Nl : X → ℝ) (ζ : ℝ) (k : Z → Fin m → X), Function.Injective k →
        ∀ (k0 : X), (∀ r, k P0.i0 r = k0) →
        (∀ i, P0.lam i = ∑ r, εl (k i r)) →
        (∀ i, ∑ r, Nl (k i r) = 2 * (m : ℝ)) →
        (∀ x, x ≠ k0 → εl k0 - ζ * (Nl k0 - 2) + Dl ≤ εl x - ζ * (Nl x - 2)) →
        (∀ x, εl x - ζ * (Nl x - 2) ≤ εl k0 - ζ * (Nl k0 - 2) + w) →
        ∀ (zc : (Fin m → Bool) → Z), Function.Injective zc →
        (∀ x, P0.g (zc x) = ∏ r : Fin m, (((eta (thg EB EA J)) (if x r then 1 else 0) : ℝ) : ℂ)) →
        ∀ (θ : ℕ → Fin m → ℝ),
          (∀ j r, H2Wired.SiteModel EB EA J P P0 (θ j r)) →
        ∀ (fp : Z → ℝ) (fs : ℕ → Z → ℝ), (∀ z, 0 ≤ fp z) → (∀ z, fp z ≤ 1) →
        (∀ j z, 0 ≤ fs j z) → (∀ j z, fs j z ≤ 1) →
        (∀ x, fp (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (N0f (qq EB EA J) s Dl w m) *
          (1 - circProb m 1 (fun r => sin (θ 1 r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m - N0f (qq EB EA J) s Dl w m)) →
        (∀ x, fs 0 (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ s (um m) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        (∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (zc x) = if x = (fun _ => false) then 0 else
          (1 - circProb m j (fun r => sin (θ j r) ^ 2) x) ^ (Ntot (qq EB EA J) s Dl w m)) →
        P.width * omitW fp P.g /
          (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1) ∧
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs := by
  obtain ⟨εs, h0, hmain, hD⟩ :=
    H2Wired.pooling_threshold_wired hJ hd hm hg hs hs1 hDl hw hV hVn
  refine ⟨εs, h0, ?_, hD⟩
  intro ε he0 he1 Z _ _ _ P P0 hc X εl Nl ζ k hk k0 hk0 hlam hN hgap hwid zc hzc hprod θ hsite fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
  exact hmain ε he0 he1 P P0 hc εl Nl ζ k hk k0 hk0 hlam hN hgap hwid zc hzc
    (supp_of_mass _ P0.g P0.norm_g zc hzc (H2Config.norm_sq_prod _ zc hprod)) hprod θ hsite fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
end H2Support
end ASQCI
