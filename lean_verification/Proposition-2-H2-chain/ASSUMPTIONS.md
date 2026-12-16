# Proposition 2 (advantage for weakly coupled H₂ molecules): assumptions

## Modeling conventions
- Configurations are occupation bitstrings of the 4m spin-orbitals in the (N_α, N_β) = (m, m) sector; Jordan–Wigner order is molecule-major.
- H_m(d_ℓ) is the electronic Hamiltonian in second quantization over Löwdin-orthonormalized fragment orbitals (B, A = normalized sums and differences of the two STO-3G hydrogen 1s functions of each molecule), with kinetic, nuclear-attraction and two-electron integrals over ℝ³ in atomic units; any constant may be added (e.g. nuclear repulsion). h_2^(r) is the same construction for one molecule.
- The construction given after the proposition is: initial state `psiInit` (η(θ_s) on the first molecule, η(π/4) on the others), pool `pool m` (all generalized spin-preserving singles and doubles), `S0 m` (the all-bonding determinant), shot allocation `alloc` with total `Ntot` (`Common/ASQCI/H2C/Model.lean`, `Common/ASQCI/H2C/Proposition2.lean`).
- For the Corollary 2 part, an ASQD set is any (possibly random) set that contains S_0 and equals the ASQCI retained set whenever every shot is valid; with noiseless sampling the two coincide.

## Implicit assumptions
- Noiseless sampling of C_0, …, C_m.

## Scope limitations
- The one-molecule facts for h_2 at d_s = 1.3 Å are a hypothesis (`H2Chem`): h_2 is Hermitian and conserves N_α and N_β; ⟨B²|h_2|B²⟩ = E_B, ⟨A²|h_2|A²⟩ = E_A, ⟨A²|h_2|B²⟩ = J with J > 0 and E_A > E_B; B² and A² couple to no other local state; for some ζ, η(θ_g) is the unique ground state of h_2 − ζ(N̂ − 2) with gap ≥ Δ_loc > 0 and width ≤ w_loc > 0; θ_g > 1/200. Computed values (Hartree, electronic): E_B = −1.38017001, E_A = −0.68773860, J = 0.21641746, θ_g = 0.2793336; with ζ = −0.0512163, Δ_loc = 0.1799493 and w_loc = 1.3702817.
