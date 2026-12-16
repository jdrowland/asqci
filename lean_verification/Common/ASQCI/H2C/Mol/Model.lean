import ASQCI.H2C.Model

/-!
# The H₂ chain Hamiltonian from molecular integrals

Concrete definition of the chain Hamiltonian `H_m(d_ℓ)` of the paper (eqn:h2-family) from Gaussian-orbital integrals, so
that `‖V_m(d_ℓ)‖ → 0` is a theorem (`V_bound`) rather than a hypothesis.

* Space `R3 = EuclideanSpace ℝ (Fin 3)`, atomic units. Each H atom carries one normalized contracted s-type
  Gaussian `χ_A(r) = 𝒩 Σ_k c_k exp(-α_k ‖r - A‖²)` (`SBasis`; STO-3G is one instance).
* Geometry: molecule `r` has atoms at `x = r (d_s + d_ℓ)` and `x = r (d_s + d_ℓ) + d_s` on the first axis.
* Fragment MOs: `B_r = (χ_{r,0} + χ_{r,1}) / √(2(1+s))`, `A_r = (χ_{r,0} - χ_{r,1}) / √(2(1-s))`, `s = ⟨χ_{r,0}, χ_{r,1}⟩`.
* Löwdin orthonormalization across the chain: `φ_i = Σ_j (S^{-1/2})_{ij} ψ_j`, `S_{ij} = ⟨ψ_i, ψ_j⟩`.
* Electronic integrals: `h_{ij} = ½⟨∇φ_i, ∇φ_j⟩ - Σ_N ∫ φ_i φ_j / ‖r - R_N‖`,
  `(ij|kl) = ∫∫ φ_i(r) φ_j(r) φ_k(r') φ_l(r') / ‖r - r'‖`.
* Second quantization on the sector: `H = Σ_{pqσ} h_{pq} a†_{pσ} a_{qσ} + ½ Σ_{pqrs,στ} (pr|qs) a†_{pσ} a†_{qτ} a_{sτ} a_{rσ}`,
  with the Jordan–Wigner words of `H2C.Model`. Nuclear repulsion is a scalar and is left out (it is covered by
  the free shift `c` of `prop2_closed`).
* The isolated molecule `hIso` is the same construction for one molecule (its own nuclei, its own MOs) on the full
  16-dimensional local Fock space.
-/

open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory Finset Real

namespace ASQCI
namespace H2C
namespace Mol

/-- physical space -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- a contracted s-type Gaussian basis function (shape only; normalized in `chi`) -/
structure SBasis where
  n : ℕ
  α : Fin n → ℝ
  c : Fin n → ℝ
  α_pos : ∀ k, 0 < α k
  c_ne : ∃ k, c k ≠ 0

/-- unnormalized contracted Gaussian centred at `A` -/
noncomputable def sfun (B : SBasis) (A : R3) (r : R3) : ℝ :=
  ∑ k, B.c k * Real.exp (-(B.α k) * ‖r - A‖ ^ 2)

/-- normalized atomic orbital centred at `A` -/
noncomputable def chi (B : SBasis) (A : R3) (r : R3) : ℝ :=
  sfun B A r / Real.sqrt (∫ x, sfun B 0 x ^ 2)

/-- point on the chain axis -/
noncomputable def axisPt (x : ℝ) : R3 := EuclideanSpace.single 0 x

/-- position of atom `a` of molecule `r` -/
noncomputable def atom (ds d : ℝ) {m : ℕ} (r : Fin m) (a : Fin 2) : R3 :=
  axisPt (r.val * (ds + d) + a.val * ds)

/-- spatial fragment orbital index: (molecule, orbital `0 = B`, `1 = A`) -/
abbrev SpIdx (m : ℕ) := Fin m × Fin 2

/-- intra-molecule overlap `s = ⟨χ_{r,0}, χ_{r,1}⟩` (independent of `r` and `d`) -/
noncomputable def sIntra (B : SBasis) (ds : ℝ) : ℝ :=
  ∫ x, chi B 0 x * chi B (axisPt ds) x

/-- fragment MOs `B_r`, `A_r` -/
noncomputable def fragMO (B : SBasis) (ds d : ℝ) {m : ℕ} (i : SpIdx m) (x : R3) : ℝ :=
  if i.2 = 0 then (chi B (atom ds d i.1 0) x + chi B (atom ds d i.1 1) x) / Real.sqrt (2 * (1 + sIntra B ds))
  else (chi B (atom ds d i.1 0) x - chi B (atom ds d i.1 1) x) / Real.sqrt (2 * (1 - sIntra B ds))

/-- overlap matrix of the fragment MOs -/
noncomputable def ovl (B : SBasis) (ds d : ℝ) (m : ℕ) : Matrix (SpIdx m) (SpIdx m) ℝ :=
  fun i j => ∫ x, fragMO B ds d i x * fragMO B ds d j x

/-- `S^{-1/2}` (continuous functional calculus) -/
noncomputable def invSqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) S

/-- Löwdin-orthonormalized orbitals `φ_i = Σ_j (S^{-1/2})_{ij} ψ_j` -/
noncomputable def lowdin (B : SBasis) (ds d : ℝ) {m : ℕ} (i : SpIdx m) (x : R3) : ℝ :=
  ∑ j, invSqrt (ovl B ds d m) i j * fragMO B ds d j x

/-- one-electron integral for orbitals `f g` and nuclei `nuc` (unit charges):
`½ (∫ ⟨∇f, ∇g⟩) - Σ_N ∫ f g / ‖x - N‖` (kinetic integral parenthesized, else the binder swallows the nuclear sum) -/
noncomputable def oneE (nuc : Finset R3) (f g : R3 → ℝ) : ℝ :=
  (1 / 2) * (∫ x, ⟪gradient f x, gradient g x⟫) - ∑ N ∈ nuc, ∫ x, f x * g x / ‖x - N‖

/-- two-electron integral `(fg|hk)` (chemists' notation) -/
noncomputable def twoE (f g h k : R3 → ℝ) : ℝ :=
  ∫ x, ∫ y, f x * g x * h y * k y / ‖x - y‖

/-- all nuclei of the chain -/
noncomputable def nuclei (ds d : ℝ) (m : ℕ) : Finset R3 :=
  univ.image (fun ra : Fin m × Fin 2 => atom ds d ra.1 ra.2)

/-- chain one-electron coefficients in the Löwdin basis -/
noncomputable def hChain (B : SBasis) (ds d : ℝ) (m : ℕ) (i j : SpIdx m) : ℝ :=
  oneE (nuclei ds d m) (lowdin B ds d i) (lowdin B ds d j)

/-- chain two-electron coefficients `(ij|kl)` in the Löwdin basis -/
noncomputable def gChain (B : SBasis) (ds d : ℝ) (m : ℕ) (i j k l : SpIdx m) : ℝ :=
  twoE (lowdin B ds d i) (lowdin B ds d j) (lowdin B ds d k) (lowdin B ds d l)

/-- spin-orbital of a spatial index and a spin -/
def so {m : ℕ} (i : SpIdx m) (σ : Fin 2) : SO m := (i.1, (i.2, σ))

/-- the second-quantized electronic Hamiltonian on the sector, from coefficients `h`, `g` -/
noncomputable def sqHam {m : ℕ} (h : SpIdx m → SpIdx m → ℝ) (g : SpIdx m → SpIdx m → SpIdx m → SpIdx m → ℝ) :
    Matrix (Cfg m) (Cfg m) ℂ :=
  (∑ p, ∑ q, ∑ σ : Fin 2, (h p q : ℂ) • wordMat [(true, so p σ), (false, so q σ)]) +
  (1 / 2 : ℂ) • ∑ p, ∑ q, ∑ r, ∑ s, ∑ σ : Fin 2, ∑ τ : Fin 2,
    (g p r q s : ℂ) • wordMat [(true, so p σ), (true, so q τ), (false, so s τ), (false, so r σ)]

/-- **the chain Hamiltonian** `H_m(d_ℓ)` (electronic part) on the `(N_α, N_β) = (m, m)` sector -/
noncomputable def HChain (B : SBasis) (ds d : ℝ) (m : ℕ) : Matrix (Cfg m) (Cfg m) ℂ :=
  sqHam (hChain B ds d m) (gChain B ds d m)

/-! ### The isolated molecule on its 16-dimensional local Fock space -/

/-- one molecule's spatial orbitals `0 = B`, `1 = A` (the MOs of the molecule at the origin, unit spacing irrelevant) -/
noncomputable def isoMO (B : SBasis) (ds : ℝ) (o : Fin 2) : R3 → ℝ :=
  fragMO B ds 0 (m := 1) (0, o)

/-- isolated-molecule integrals (its own two nuclei) -/
noncomputable def hIsoCoef (B : SBasis) (ds : ℝ) (o o' : Fin 2) : ℝ :=
  oneE {axisPt 0, axisPt ds} (isoMO B ds o) (isoMO B ds o')
noncomputable def gIsoCoef (B : SBasis) (ds : ℝ) (o1 o2 o3 o4 : Fin 2) : ℝ :=
  twoE (isoMO B ds o1) (isoMO B ds o2) (isoMO B ds o3) (isoMO B ds o4)

/-- action of a ladder word on a local occupation (full Fock space, JW order `2o + σ`), as a matrix -/
noncomputable def locWordMat (w : List (Ladder 1)) : Matrix (Orb → Bool) (Orb → Bool) ℂ := fun y x =>
  match applyWord w (fun p : SO 1 => x p.2) with
  | some (x', s) => if (fun o : Orb => x' (0, o)) = y then (s : ℂ) else 0
  | none => 0

/-- **the isolated H₂ Hamiltonian** `h_2` (electronic) on the full local Fock space -/
noncomputable def hIso (B : SBasis) (ds : ℝ) : Matrix (Orb → Bool) (Orb → Bool) ℂ :=
  (∑ p : Fin 2, ∑ q : Fin 2, ∑ σ : Fin 2,
      (hIsoCoef B ds p q : ℂ) • locWordMat [(true, ((0 : Fin 1), (p, σ))), (false, ((0 : Fin 1), (q, σ)))]) +
  (1 / 2 : ℂ) • ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
    (gIsoCoef B ds p r q s : ℂ) • locWordMat [(true, ((0 : Fin 1), (p, σ))), (true, ((0 : Fin 1), (q, τ))),
      (false, ((0 : Fin 1), (s, τ))), (false, ((0 : Fin 1), (r, σ)))]

end Mol
end H2C
end ASQCI
