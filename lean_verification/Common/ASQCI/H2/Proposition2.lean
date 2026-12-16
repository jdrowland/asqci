import Mathlib
import ASQCI.H2.ConfigSupport
import ASQCI.H2.Asymptotics

/-!
# H2 chain: Proposition 2, assembled (Appendix C.2)

The final statement `pooling_advantage` of Proposition `prop:h2-pooling-advantage`, together with the
`N_tot = O(2^m [m + log m])` bound on the shot budget.
-/

open Real ASQCI.H2Pair ASQCI.H2Pert ASQCI.H2Alloc ASQCI.H2Adv ASQCI.H2Group ASQCI.H2Sel ASQCI.H2Opt

namespace ASQCI
namespace H2Prop2

lemma um_eq_u {m : ℕ} (hm : 1 ≤ m) : ASQCI.H2Alloc.um m = ASQCI.H2Asymptotics.u m := by
  unfold ASQCI.H2Alloc.um ASQCI.H2Asymptotics.u
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [pow_succ]
  field_simp

lemma Ntot_eq {m : ℕ} (hm : 1 ≤ m) (q s Dl w : ℝ) :
    ASQCI.H2Alloc.Ntot q s Dl w m = ASQCI.H2Asymptotics.Ntot w Dl q s m := by
  unfold ASQCI.H2Alloc.Ntot ASQCI.H2Asymptotics.Ntot
  rw [um_eq_u hm]
  rfl


/-- **Proposition 2 (H2-chain pooling advantage), assembled.**
Fixed isolated-pair data `EB EA J` (`δ = (EA-EB)/2 > 0`, `J > 0`, `θ_g > 1/200`, `s = sin² θ_s < 1`
with `θ_s = π/4 + 2θ_g - 1/100`), local gap/width `Dl, w > 0`.  For every `m ≥ 2` and every
perturbation-size function `Vn m d ≥ 0 → 0` (`‖V_m(d_l)‖ ≤ Vn m d_l`, `d_l → ∞`), there is a finite
`D = d_l*(m)` such that for all `d ≥ D`, every decoupled/true pair `(P0, P)` with `‖H-H0‖ ≤ Vn m d`
satisfying the convention hypotheses (product-eigenbasis chemistry data, product form of the reference
ground state, site global-minimum optimality of reoptimized angles, circuit shapes fp/fs of the pooled
and single QSCI) has `W M_pool / (Δ min_j M_j^single) < 1`.  Moreover `N_tot = O(2^m [m + log m])`. -/
theorem pooling_advantage {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA)
    (hg : 1 / 200 < thg EB EA J) (hs1 : sin (ths EB EA J) ^ 2 < 1)
    {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {Vn : ℕ → ℝ → ℝ}
    (hV : ∀ m, Filter.Tendsto (Vn m) Filter.atTop (nhds 0)) (hVn : ∀ m d, 0 ≤ Vn m d) :
    Asymptotics.IsBigO Filter.atTop
      (fun m : ℕ => (ASQCI.H2Alloc.Ntot (qq EB EA J) (sin (ths EB EA J) ^ 2) Dl w m : ℝ))
      (fun m : ℕ => (2 : ℝ) ^ m * ((m : ℝ) + Real.log m)) ∧
    ∀ (m : ℕ) (hm : 2 ≤ m), ∃ D : ℝ, ∀ d ≥ D,
      ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 (Vn m d) →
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
          (1 - circ0 ⟨0, by omega⟩ (sin (ths EB EA J) ^ 2) (um m) x) ^
              (N0f (qq EB EA J) (sin (ths EB EA J) ^ 2) Dl w m) *
          (1 - circProb m 1 (fun r => sin (θ 1 r) ^ 2) x) ^
              (ASQCI.H2Alloc.Ntot (qq EB EA J) (sin (ths EB EA J) ^ 2) Dl w m -
                N0f (qq EB EA J) (sin (ths EB EA J) ^ 2) Dl w m)) →
        (∀ x, fs 0 (zc x) = if x = (fun _ => false) then 0 else
          (1 - circ0 ⟨0, by omega⟩ (sin (ths EB EA J) ^ 2) (um m) x) ^
            (ASQCI.H2Alloc.Ntot (qq EB EA J) (sin (ths EB EA J) ^ 2) Dl w m)) →
        (∀ j, 1 ≤ j → j ≤ m → ∀ x, fs j (zc x) = if x = (fun _ => false) then 0 else
          (1 - circProb m j (fun r => sin (θ j r) ^ 2) x) ^
            (ASQCI.H2Alloc.Ntot (qq EB EA J) (sin (ths EB EA J) ^ 2) Dl w m)) →
        P.width * omitW fp P.g /
          (P.gap * (Finset.range (m + 1)).inf' ⟨0, by simp⟩ (fun j => omitW (fs j) P.g)) < 1 := by
  set s : ℝ := sin (ths EB EA J) ^ 2 with hsdef
  have hs : 1 / 2 < s := seed_s hJ hd hg
  have hq := q_mem (EB := EB) (EA := EA) hJ hd
  refine ⟨?_, ?_⟩
  · have := ASQCI.H2Asymptotics.ntot_isBigO hq.1 hq.2 hs hs1.le hw hDl
    refine this.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [Ntot_eq hm]; rfl
  · intro m hm
    obtain ⟨εs, h0, hmain, D, hD⟩ :=
      H2Support.pooling_threshold_nosupp (m := m) hJ hd hm hg hs hs1 hDl hw (hV m) (hVn m)
    refine ⟨D, fun d hd' => ?_⟩
    intro Z _ _ _ P P0 hc X εl Nl ζ k hk k0 hk0 hlam hN hgap hwid zc hzc hprod θ hsite fp fs
      hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
    exact hmain (Vn m d) (hVn m d) (hD d hd') P P0 hc εl Nl ζ k hk k0 hk0 hlam hN hgap hwid zc hzc
      hprod θ hsite fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
end H2Prop2
end ASQCI
