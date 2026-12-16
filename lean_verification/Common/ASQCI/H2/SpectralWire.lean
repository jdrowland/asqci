import Mathlib
import ASQCI.H2.Optimality
import ASQCI.H2.Trajectory

/-!
# H2 chain: spectral hypotheses of the pooling threshold (Appendix C.2)

Discharges the gap and width hypotheses of `pooling_threshold_optimal` by the reference spectrum
`H2Traj.reference_spectrum` (eqn:h2-reference-spectrum).
-/

open Real ASQCI.H2Pair ASQCI.H2Pert ASQCI.H2Alloc ASQCI.H2Adv ASQCI.H2Group ASQCI.H2Sel ASQCI.H2Opt

namespace ASQCI
namespace H2Final

/-- `pooling_threshold_optimal` with the spectral hypotheses `Δ_loc ≤ gap(P0)`, `width(P0) ≤ m w_loc`
discharged by `H2Traj.reference_spectrum` from the product-eigenbasis data of the decoupled
Hamiltonian (local quantum numbers `k`, local energies/numbers, chemical potential `ζ`, local gap/width). -/
theorem pooling_threshold_spectral {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < Dl / 2 ∧ εs < J ∧ εs < dl EB EA / 2 ∧
      (∀ ε, 0 ≤ ε → ε ≤ εs → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nontrivial Z]
        (P P0 : Setting Z), Close P P0 ε →
        ∀ {X : Type} (εl Nl : X → ℝ) (ζ : ℝ) (k : Z → Fin m → X), Function.Injective k →
        ∀ (k0 : X), (∀ r, k P0.i0 r = k0) →
        (∀ i, P0.lam i = ∑ r, εl (k i r)) →
        (∀ i, ∑ r, Nl (k i r) = 2 * (m : ℝ)) →
        (∀ x, x ≠ k0 → εl k0 - ζ * (Nl k0 - 2) + Dl ≤ εl x - ζ * (Nl x - 2)) →
        (∀ x, εl x - ζ * (Nl x - 2) ≤ εl k0 - ζ * (Nl k0 - 2) + w) →
        ∀ (zc : (Fin m → Bool) → Z), Function.Injective zc →
        (∀ z, z ∉ Set.range zc → P0.g z = 0) →
        (∀ x, ‖P0.g (zc x)‖ ^ 2 = mu (qq EB EA J) x) →
        ∀ (θ : ℕ → Fin m → ℝ),
          (∀ j r, ∃ (v : ℝ → ℝ) (v' : ℝ), (∀ t, |v t| ≤ ε) ∧
            (∀ t, energy EB EA J (θ j r) + v (θ j r) ≤ energy EB EA J t + v t) ∧
            HasDerivAt v v' (θ j r) ∧ |v'| ≤ 2 * ε) →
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
  obtain ⟨εs, h0, h1, h2, h3, hmain, hD⟩ := pooling_threshold_optimal hJ hd hm hs hs1 hDl hw hV hVn
  refine ⟨εs, h0, h1, h2, h3, ?_, hD⟩
  intro ε he0 he1 Z _ _ _ P P0 hc X εl Nl ζ k hk k0 hk0 hlam hsec hgap hwid zc hinj hsupp hmu θ hopt fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
  have hsp := H2Traj.reference_spectrum P0 εl Nl ζ k hk k0 hk0 hlam
    (by simpa using hsec) hDl.le hgap hwid
  simp only [Fintype.card_fin] at hsp
  exact hmain ε he0 he1 P P0 hc hsp.1 hsp.2 zc hinj hsupp hmu θ hopt fp fs hfp0 hfp1 hfs0 hfs1 hfp hfs0' hfsj
end H2Final
end ASQCI
