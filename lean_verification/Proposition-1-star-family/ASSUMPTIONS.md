# Proposition 1 (advantage for the star Hamiltonian family): assumptions

## Modeling conventions
- Algorithm 2 is modeled directly on the one-excitation amplitudes (each A_ik acts as a plane rotation), not through the general `Adapt.Run`; each reoptimization is assumed to return a global minimizer (`IsGlobalOpt`), so the safeguard branch is not modeled.
- Fermionic signs are any sign function satisfying `SignOK`.
- Δ and W are those of the full 2^(p+1)-dimensional space.
- For the Corollary 2 part, an ASQD set is any (possibly random) set that contains S_0 and equals the ASQCI retained set whenever every shot is valid; with noiseless sampling the two coincide.

## Implicit assumptions
- Noiseless sampling (F_j = 1), stated as hypotheses `hq_leaf`, `hq_out` relating shot probabilities to the ADAPT states; for the Corollary 2 part also `M.P j none = 0`.
