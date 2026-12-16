import Mathlib
import ASQCI.H2.Optimality
import ASQCI.H2.Trajectory
import ASQCI.H2.SpectralWire
import ASQCI.H2.SelectionPert

/-!
# H2 chain: finite-coupling pooling threshold with the trajectory discharged (Appendix C.2)

Combines the finite-coupling threshold with the selection radius of the perturbed ADAPT selection
(`SelectionPert`), shrinking `ε*` so that the selection hypotheses hold as well.
-/

open Real ASQCI.H2Pair ASQCI.H2Pert ASQCI.H2Alloc ASQCI.H2Adv ASQCI.H2Group ASQCI.H2Sel ASQCI.H2Opt

namespace ASQCI
namespace H2Final

/-- **Finite-coupling pooling threshold** (Proposition `prop:h2-pooling-advantage`) with the spectral
data, the single-site optimality and the selection hypotheses discharged: there is `ε* > 0` such that
for all `‖H - H⁰‖ ≤ ε ≤ ε*` the ADAPT selection hypotheses hold and the ratio
`W M_pool / (Δ min_j M_j^single)` is `< 1`; moreover `‖V(d)‖ ≤ ε*` for all large `d`. -/
theorem pooling_threshold_final {EB EA J : ℝ} (hJ : 0 < J) (hd : 0 < dl EB EA) {m : ℕ} (hm : 2 ≤ m) {s : ℝ}
    (hg : 1 / 200 < thg EB EA J) (hs : 1/2 < s) (hs1 : s < 1) {w Dl : ℝ} (hDl : 0 < Dl) (hw : 0 < w)
    {Vn : ℝ → ℝ}
    (hV : Filter.Tendsto Vn Filter.atTop (nhds 0)) (hVn : ∀ d, 0 ≤ Vn d) :
    ∃ εs : ℝ, 0 < εs ∧ εs < Dl / 2 ∧ εs < J ∧ εs < dl EB EA / 2 ∧
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r1 : ι) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
        4 * ε < H2Traj.gradLoc EB EA J r1 (H2Traj.phi0 EB EA J r1) - 2 * dl EB EA ∧ 3 * ε < dl EB EA) ∧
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
      ∃ D : ℝ, ∀ d ≥ D, Vn d ≤ εs 
:= by
  obtain ⟨εs, h0, h1, h2, h3, hmain, hD⟩ := pooling_threshold_spectral hJ hd hm hs hs1 hDl hw hV hVn
  set G : ℝ := 2 * Om EB EA J * Real.sin (2 * (ths EB EA J - thg EB EA J)) with hG
  have hGs : 2 * dl EB EA < G := by
    have := H2Pair.seed_G hJ hd hg
    rw [hG]; exact this
  have hsel : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r1 : ι),
      H2Traj.gradLoc EB EA J r1 (H2Traj.phi0 EB EA J r1) = G := by
    intro ι _ _ r1
    rw [H2Traj.gradLoc_eq hJ hd]; simp [H2Traj.phi0, hG]
  set ε1 : ℝ := min εs (min ((G - 2 * dl EB EA) / 5) (dl EB EA / 4)) with hε1
  have hε1pos : 0 < ε1 := lt_min h0 (lt_min (by linarith) (by linarith))
  have hε1s : ε1 ≤ εs := min_le_left _ _
  have hε1a : ε1 ≤ (G - 2 * dl EB EA) / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1b : ε1 ≤ dl EB EA / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε1, hε1pos, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro ι _ _ r1 ε he0 he1
    rw [hsel ι r1]; constructor <;> linarith
  · intro ε he0 he1 Z _ _ _ P P0 hc
    exact hmain ε he0 (he1.trans hε1s) P P0 hc
  · have hev := (hV.eventually (Iic_mem_nhds hε1pos)).exists_forall_of_atTop
    obtain ⟨D, hD'⟩ := hev
    exact ⟨D, fun d hd' => hD' d hd'⟩
end H2Final
end ASQCI
