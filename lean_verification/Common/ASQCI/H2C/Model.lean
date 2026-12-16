import ASQCI.Adapt.Algorithm
import ASQCI.Sampling.Shots
import ASQCI.H2.PairBlock

/-!
# H₂ chain (Proposition 2): concrete fermionic model

Definitions underlying the proof of Proposition 2 (`prop2_sto3g`), which derives the ADAPT trajectory
rather than assuming it.

* Spin-orbitals of the chain: `SO m = Fin m × Orb`, `Orb = Fin 2 × Fin 2` = (spatial orbital, spin),
  orbital `0` = bonding `B`, `1` = antibonding `A`; spin `0` = α, `1` = β.
  Jordan–Wigner order is molecule-major: `rank (r, (o, σ)) = 4 r + 2 o + σ`.
* Configurations `Occ m = SO m → Bool`; the sector `Cfg m` has `N_α = N_β = m`.
* Fermionic operators are defined by their action on occupation bitstrings with JW signs
  (`applyWord`); a generalized single `a†_p a_q` / double `a†_p a†_q a_r a_s` (spin-preserving)
  gives the anti-Hermitian generator `T - T†`. `pool m` is the set of all of them.
* `locM r M`: a local operator on molecule `r` given by its 16×16 matrix `M` on that molecule's
  occupations (for parity-even, number-conserving `M` this is the fermionic operator: JW signs cancel
  in a molecule-contiguous ordering). `H0 h = Σ_r locM r h`.
* `H2Chem`: the one-molecule STO-3G inputs (numerical inputs, not derived in Lean).
* `GlobalOpt`: "each optimization in Algorithm 2 returns a global minimizer over all appended angles".
-/

open scoped InnerProductSpace ComplexOrder
open Finset Matrix ASQCI.Adapt

namespace ASQCI
namespace H2C

/-- one molecule's spin-orbitals: (spatial orbital `0 = B`, `1 = A`) × (spin `0 = α`, `1 = β`) -/
abbrev Orb := Fin 2 × Fin 2
/-- spin-orbitals of an `m`-molecule chain -/
abbrev SO (m : ℕ) := Fin m × Orb
/-- occupation bitstrings -/
abbrev Occ (m : ℕ) := SO m → Bool

/-- Jordan–Wigner position (molecule-major) -/
def rank {m : ℕ} (p : SO m) : ℕ := 4 * p.1.val + 2 * p.2.1.val + p.2.2.val

/-- number of occupied spin-orbitals of spin `σ` -/
def nSpin {m : ℕ} (x : Occ m) (σ : Fin 2) : ℕ :=
  (univ.filter (fun p : SO m => p.2.2 = σ ∧ x p = true)).card

/-- the fixed-`(N_α, N_β) = (m, m)` sector -/
def Cfg (m : ℕ) := {x : Occ m // nSpin x 0 = m ∧ nSpin x 1 = m}

instance (m : ℕ) : Fintype (Cfg m) := by unfold Cfg; infer_instance
instance (m : ℕ) : DecidableEq (Cfg m) := by unfold Cfg; infer_instance

/-- number of occupied spin-orbitals strictly before `p` in JW order -/
def below {m : ℕ} (x : Occ m) (p : SO m) : ℕ :=
  (univ.filter (fun q : SO m => rank q < rank p ∧ x q = true)).card

/-- one fermionic ladder operator: `(true, p)` = `a†_p`, `(false, p)` = `a_p` -/
abbrev Ladder (m : ℕ) := Bool × SO m

/-- action of one ladder operator on a signed basis state -/
def applyLadder {m : ℕ} (o : Ladder m) : Option (Occ m × ℤ) → Option (Occ m × ℤ)
  | none => none
  | some (x, s) =>
    if (x o.2 = true) = o.1 then none   -- a† on occupied / a on empty gives 0
    else some (Function.update x o.2 o.1, s * (-1) ^ below x o.2)

/-- action of a word `o₁ o₂ … o_k` (operator product, rightmost acts first) on a basis state -/
def applyWord {m : ℕ} (w : List (Ladder m)) (x : Occ m) : Option (Occ m × ℤ) :=
  w.foldr applyLadder (some (x, 1))

/-- matrix of the operator given by a word, compressed to the sector -/
def wordMat {m : ℕ} (w : List (Ladder m)) : Matrix (Cfg m) (Cfg m) ℂ := fun y x =>
  match applyWord w x.1 with
  | some (x', s) => if x' = y.1 then (s : ℂ) else 0
  | none => 0

/-- spin of a spin-orbital -/
def spin {m : ℕ} (p : SO m) : Fin 2 := p.2.2

/-- generalized single excitation `a†_p a_q`, `p ≠ q`, same spin -/
def IsSingle {m : ℕ} (p q : SO m) : Prop := p ≠ q ∧ spin p = spin q
/-- generalized double excitation `a†_p a†_q a_r a_s`, spin-preserving -/
def IsDouble {m : ℕ} (p q r s : SO m) : Prop :=
  p ≠ q ∧ r ≠ s ∧
  ((spin p = spin s ∧ spin q = spin r) ∨ (spin p = spin r ∧ spin q = spin s))

instance {m : ℕ} (p q : SO m) : Decidable (IsSingle p q) := by unfold IsSingle; infer_instance
instance {m : ℕ} (p q r s : SO m) : Decidable (IsDouble p q r s) := by unfold IsDouble; infer_instance

def singleWord {m : ℕ} (p q : SO m) : List (Ladder m) := [(true, p), (false, q)]
def doubleWord {m : ℕ} (p q r s : SO m) : List (Ladder m) := [(true, p), (true, q), (false, r), (false, s)]

/-- generator `T - T†` of a word, as an operator on `ℂ^{Cfg m}` -/
noncomputable def gen {m : ℕ} (w : List (Ladder m)) : Op (Cfg m) :=
  Matrix.toEuclideanCLM (n := Cfg m) (𝕜 := ℂ) (wordMat w - (wordMat w).conjTranspose)

open Classical in
/-- **The ADAPT pool**: all generalized, spin-number-preserving single and double transfer
generators `A = T - T†`. -/
noncomputable def pool (m : ℕ) : Finset (Op (Cfg m)) :=
  ((univ.filter (fun pq : SO m × SO m => IsSingle pq.1 pq.2)).image
      (fun pq => gen (singleWord pq.1 pq.2))) ∪
  ((univ.filter (fun t : SO m × SO m × SO m × SO m => IsDouble t.1 t.2.1 t.2.2.1 t.2.2.2)).image
      (fun t => gen (doubleWord t.1 t.2.1 t.2.2.1 t.2.2.2)))

/-- the local pair-transfer word `a†_{Aα} a†_{Aβ} a_{Bβ} a_{Bα}` on molecule `r` (B² → A²) -/
def pairWord {m : ℕ} (r : Fin m) : List (Ladder m) :=
  doubleWord (r, (1, 0)) (r, (1, 1)) (r, (0, 1)) (r, (0, 0))

/-! ### Paired configurations and product states -/

/-- molecule `r` doubly occupies orbital `B` (`b r = false`) or `A` (`b r = true`) -/
def pairedOcc {m : ℕ} (b : Fin m → Bool) : Occ m :=
  fun p => decide (p.2.1 = if b p.1 then 1 else 0)

/-- local (one-molecule) occupation of molecule `r` -/
def locOcc {m : ℕ} (x : Occ m) (r : Fin m) : Orb → Bool := fun o => x (r, o)

/-- per-spin local electron count -/
def nLoc (y : Orb → Bool) (σ : Fin 2) : ℕ := (univ.filter (fun o : Orb => o.2 = σ ∧ y o = true)).card

/-- the doubly-occupied local states `B²` and `A²` -/
def B2 : Orb → Bool := fun o => decide (o.1 = 0)
def A2 : Orb → Bool := fun o => decide (o.1 = 1)

/-- local operator on molecule `r`: `(locM r M) y x = M (y_r) (x_r)` if `y, x` agree off molecule `r` -/
def locM {m : ℕ} (r : Fin m) (M : Matrix (Orb → Bool) (Orb → Bool) ℂ) : Matrix (Cfg m) (Cfg m) ℂ :=
  fun y x => if ∀ r', r' ≠ r → locOcc y.1 r' = locOcc x.1 r' then M (locOcc y.1 r) (locOcc x.1 r) else 0

/-- `H^(0) = Σ_r h^(r)` -/
def H0 {m : ℕ} (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) : Matrix (Cfg m) (Cfg m) ℂ :=
  ∑ r : Fin m, locM r h

/-- local number operator minus 2 (diagonal) -/
def nMinus2 : Matrix (Orb → Bool) (Orb → Bool) ℂ :=
  Matrix.diagonal fun y => ((nLoc y 0 + nLoc y 1 : ℕ) : ℂ) - 2

/-- the local vector of `η(θ) = cos θ |B²⟩ - sin θ |A²⟩` in the 16-dim local Fock space -/
noncomputable def etaLoc (θ : ℝ) : EuclideanSpace ℂ (Orb → Bool) :=
  (EuclideanSpace.single B2 (Real.cos θ : ℂ)) + (EuclideanSpace.single A2 (-(Real.sin θ) : ℂ))

/-- **One-molecule STO-3G inputs** (numerical values for `d_s = 1.3 Å`; not derived in Lean).
`EB, EA, J`: the `{B², A²}` block; `Dl, w`: gap and width bound of `h - ζ(N̂ - 2)`. -/
structure H2Chem (h : Matrix (Orb → Bool) (Orb → Bool) ℂ) (EB EA J Dl w : ℝ) : Prop where
  herm : h.IsHermitian
  /-- number- and spin-conserving -/
  conserve : ∀ y x, h y x ≠ 0 → nLoc y 0 = nLoc x 0 ∧ nLoc y 1 = nLoc x 1
  blockB : h B2 B2 = EB
  blockA : h A2 A2 = EA
  blockJ : h A2 B2 = J
  /-- `B²` and `A²` couple to nothing else -/
  closed : ∀ y, y ≠ B2 → y ≠ A2 → h y B2 = 0 ∧ h y A2 = 0
  /-- chemical potential: `η(θ_g)` is the unique ground state of `h' = h - ζ(N̂ - 2)`, with
  gap `≥ Dl` and width `≤ w` (as quadratic-form inequalities around its energy `e`) -/
  chempot : ∃ ζ e : ℝ,
    (∀ v : EuclideanSpace ℂ (Orb → Bool),
      Dl * (‖v‖ ^ 2 - ‖⟪etaLoc (H2Pair.thg EB EA J), v⟫_ℂ‖ ^ 2) ≤ qf (h - (ζ : ℂ) • nMinus2) v - e * ‖v‖ ^ 2) ∧
    (∀ v : EuclideanSpace ℂ (Orb → Bool), qf (h - (ζ : ℂ) • nMinus2) v - e * ‖v‖ ^ 2 ≤ w * ‖v‖ ^ 2) ∧
    qf (h - (ζ : ℂ) • nMinus2) (etaLoc (H2Pair.thg EB EA J)) = e
  J_pos : 0 < J
  dl_pos : 0 < H2Pair.dl EB EA
  thg_gt : 1 / 200 < H2Pair.thg EB EA J
  Dl_pos : 0 < Dl
  w_pos : 0 < w

/-- both spin counts of a paired configuration equal `m` -/
lemma nSpin_pairedOcc {m : ℕ} (b : Fin m → Bool) (σ : Fin 2) : nSpin (pairedOcc b) σ = m := by
  have : (univ.filter (fun p : SO m => p.2.2 = σ ∧ pairedOcc b p = true))
      = univ.image (fun r : Fin m => (r, ((if b r then (1 : Fin 2) else 0), σ))) := by
    ext ⟨r, o, s⟩
    simp only [pairedOcc, mem_filter, mem_univ, true_and, mem_image, decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hs, ho⟩; exact ⟨r, rfl, ho.symm, hs.symm⟩
    · rintro ⟨r', rfl, ho, hs⟩; exact ⟨hs.symm, ho.symm⟩
  unfold nSpin; rw [this, card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
  simp

/-- the paired configuration `z(b)` as a sector element -/
noncomputable def zc {m : ℕ} (b : Fin m → Bool) : Cfg m :=
  ⟨pairedOcc b, nSpin_pairedOcc b 0, nSpin_pairedOcc b 1⟩

/-- product state `⊗_r η(φ_r) = Σ_b Π_r η(φ_r)_{b_r} |z(b)⟩` -/
noncomputable def prodState {m : ℕ} (φ : Fin m → ℝ) : EuclideanSpace ℂ (Cfg m) :=
  ∑ b : Fin m → Bool, ((∏ r, H2Pair.eta (φ r) (if b r then 1 else 0) : ℝ) : ℂ) • EuclideanSpace.single (zc b) 1

/-- initial angles: `θ_s` on molecule `0`, `π/4` elsewhere -/
noncomputable def phiInit (EB EA J : ℝ) {m : ℕ} : Fin m → ℝ :=
  fun r => if r.val = 0 then H2Pair.ths EB EA J else Real.pi / 4

/-- `|ψ_0⟩ = |η(θ_s)⟩ ⊗ |η(π/4)⟩^{⊗(m-1)}` -/
noncomputable def psiInit (EB EA J : ℝ) (m : ℕ) : EuclideanSpace ℂ (Cfg m) := prodState (phiInit EB EA J)

/-- `S_0` = the all-bonding determinant -/
noncomputable def S0 (m : ℕ) : Finset (Cfg m) := {zc (fun _ => false)}

/-! ### Global reoptimization in Algorithm 2 -/

/-- the ansatz `e^{θ_j A_j} ⋯ e^{θ_1 A_1}` (`C_0 = 1`) with generators `A 1, A 2, …` -/
noncomputable def ansatz {Z : Type*} [Fintype Z] [DecidableEq Z] (A : ℕ → Op Z) :
    (j : ℕ) → (Fin j → ℝ) → Op Z
  | 0, _ => 1
  | j + 1, θ => ev (A (j + 1)) (θ (Fin.last j)) * ansatz A j (fun i => θ i.castSucc)

/-- **"each optimization in Algorithm 2 returns a global minimizer"**: the optimizer's output at
iteration `j+1` is the ansatz at a global minimizer of the circuit energy over all `j+1` angles. -/
def GlobalOpt {Z : Type*} [Fintype Z] [DecidableEq Z] [Nontrivial Z] {P : Setting Z}
    {pool : Finset (Op Z)} {Λ : ℝ} {ψ0 : EuclideanSpace ℂ Z} {p : ℕ} (R : Run P pool Λ ψ0 p) : Prop :=
  ∀ j, j < p → ∃ θ : Fin (j + 1) → ℝ, R.Copt (j + 1) = ansatz R.A (j + 1) θ ∧
    ∀ θ' : Fin (j + 1) → ℝ, Ecirc P ψ0 (ansatz R.A (j + 1) θ) ≤ Ecirc P ψ0 (ansatz R.A (j + 1) θ')

end H2C
end ASQCI
