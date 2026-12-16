# ASQCI formalization

Lean 4 / Mathlib formalization of the labeled results of
*ASQCI: Accumulated Sample Quantum Configuration Interaction* (draft of 2026-12-15).

Each folder is one labeled result of the paper, in order of appearance:

| Folder | Paper result |
|---|---|
| [`Theorem-1-ASQCI-convergence/`](Theorem-1-ASQCI-convergence/) | Theorem 1 (ASQCI convergence) |
| [`Corollary-1-ASQD-convergence/`](Corollary-1-ASQD-convergence/) | Corollary 1 (ASQD convergence) |
| [`Theorem-2-ASQCI-advantage/`](Theorem-2-ASQCI-advantage/) | Theorem 2 (ASQCI advantage) |
| [`Corollary-2-ASQD-advantage/`](Corollary-2-ASQD-advantage/) | Corollary 2 (ASQD advantage) |
| [`Proposition-1-star-family/`](Proposition-1-star-family/) | Proposition 1 (advantage for the star Hamiltonian family) |
| [`Proposition-2-H2-chain/`](Proposition-2-H2-chain/) | Proposition 2 (advantage for weakly coupled H₂ molecules) |
| [`Proposition-3-noise/`](Proposition-3-noise/) | Proposition 3 (advantage under noise) |
| [`Lemma-1/`](Lemma-1/) | Lemma 1 |
| [`Lemma-2/`](Lemma-2/) | Lemma 2 (energy bounds from omitted probability) |

In every folder:
- **`STATEMENT.md`**: the paper's statement as LaTeX, copied verbatim from the paper source by script (a SHA-256 of the
  block is recorded so edits are detectable), followed by the formal Lean statement as printed by Lean itself and a link
  to its proof. Lean checks the formal statement; ASSUMPTIONS.md records how it corresponds to the LaTeX.
- **`ASSUMPTIONS.md`**: modeling conventions, implicit assumptions and scope limitations, where otherwise ambiguous.
- **`<Name>.lean`**: names the Lean proof after the paper and prints its axioms when checked.

`Common/` holds the library with all definitions and proofs (module prefix `ASQCI`):

| Directory | Contents |
|---|---|
| `Core/`, `Spectral/` | the spectral setting (ground state, gap, width) and Lemma 2 |
| `Adapt/` | Algorithm 2 (ADAPT with the safeguard) and Lemma 1 |
| `Sampling/` | the finite shot model, retained sets and omitted weights |
| `Convergence/` | Theorem 1 and Corollary 1 |
| `Advantage/` | Theorem 2, Corollary 2 and configuration recovery under noiseless sampling |
| `Star/` | the star Hamiltonian family (Proposition 1) |
| `H2/`, `H2C/` | the H₂ chain: allocation and perturbation bounds, the fermionic model, the ADAPT trajectory (Proposition 2) |
| `H2C/Mol/` | the chain Hamiltonian from STO-3G molecular integrals and the bound ‖V_m(d_ℓ)‖ = O(1/d_ℓ) |
| `Noise/` | depolarizing sampling and Proposition 3 |

## Reading the Lean statements
| Lean | Meaning |
|---|---|
| `Setting Z` | Hermitian H on the symmetry sector ℂ^Z with a unique ground state g; `E0`, `E1`, `Emax`, `gap` = E₁ − E₀, `width` = E_max − E₀, `mu z` = \|⟨z\|g⟩\|² |
| `Adapt.Run P pool Λ ψ0 p` | a run of Algorithm 2 (ADAPT) for p iterations: largest-gradient selection, optimizer step and safeguard; `C j` is the circuit after j iterations |
| `Shots.ShotModel Z ι` | per-circuit outcome distributions on valid configurations and an invalid outcome; `q M j z` is the probability of z |
| `Shots.retained S0 ω` | S₀ together with every valid configuration observed in the outcome ω |
| `ES H S` | lowest eigenvalue of H compressed to span S (E(S) in the paper) |
| `Shots.Mpool`, `Shots.expect` | M_pool of eqn:pooled-omitted-weight, and expectation over independent shots |

## Modeling conventions shared by all results
- The Hilbert space is the symmetry sector with a finite configuration basis.
- E_p is the lowest eigenvalue of H compressed to the span of S_p. For ASQCI, S_p consists of S_0 and all observed valid configurations. ASQD additionally incorporates configuration recovery.
- Finite-depth expectations are computed over finite probability spaces. Almost-sure convergence is formulated using the product measure over an infinite sequence of shots.

## Additional checks
`ASQCI.H2C.Mol.prop2_sto3g_nonvacuous` (`Common/ASQCI/H2C/Mol/NonVacuity.lean`) proves that the hypotheses of
Proposition 2 are jointly satisfiable for the
STO-3G chain Hamiltonian at large d_ℓ (a unique ground state, an ADAPT run with global minimizers, and a noiseless
shot model exist), given the one-molecule facts below.

## Inputs not derived in Lean
- Proposition 2 takes the one-molecule facts about STO-3G H₂ at d_s = 1.3 Å as a hypothesis (`H2Chem`, listed in
  `Proposition-2-H2-chain/ASSUMPTIONS.md`). They were checked numerically for the Hamiltonian defined in Lean.

## Checking
Requires Lean `leanprover/lean4:v4.37.0-rc2` and Mathlib at the commit pinned in `lake-manifest.json`.
```
lake exe cache get      # Mathlib build cache
lake build              # builds Common/ and every result folder
lake env lean Lemma-1/Lemma1.lean   # prints the statement and its axioms
```
Every result depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorry`).

