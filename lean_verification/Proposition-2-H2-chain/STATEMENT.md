# Proposition 2 (advantage for weakly coupled H₂ molecules)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{prop:h2-pooling-advantage}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: 2910e65b92550fb347338d4b21c42306925411d8fbb65613addfbfc6622626f0`

```latex
\begin{proposition}[Advantage for weakly coupled H$_2$ molecules]
\label{prop:h2-pooling-advantage}
For every $m\ge2$, 
there exists an initial state, an ADAPT generator pool
$\mathcal A$, an initial set $\mathcal S_0$, and a shot allocation strategy $\{N_j\}$
such that, when each optimization in Algorithm~\ref{alg:adapt} returns a global minimizer,  there is a finite separation
$d_\ell^\star(m)$ for which the Hamiltonians in
Eqn.~\eqref{eqn:h2-family} satisfy
\begin{equation}
\label{eqn:h2-advantage-certificate}
    \frac{W M_{\mathrm{pool}}}
    {\Delta\min_{0\le j\le p}M_j^{\mathrm{single}}}
    <1
\end{equation}
for all $d_\ell\ge d_\ell^\star(m)$, with $p=m$
ADAPT updates. Thus, the advantage conditions of
Theorem~\ref{thm:adapt-qsci-advantage} and Corollary~\ref{thm:adapt-sqd-advantage} hold.
\end{proposition}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Proposition_2` — advantage condition and expected-energy advantage over C_0, …, C_m (Theorem 2 part)
`ASQCI.H2C.Mol.prop2_sto3g`, proved at [`Common/ASQCI/H2C/Mol/Proposition2.lean` line 136](../Common/ASQCI/H2C/Mol/Proposition2.lean#L136)

```lean
@ASQCI.H2C.Mol.prop2_sto3g : ∀ {EB EA J Dl w : ℝ},
  ASQCI.H2C.H2Chem (ASQCI.H2C.Mol.hIso ASQCI.H2C.Mol.sto3gH ASQCI.H2C.Mol.dsH2) EB EA J Dl w →
    ((fun m => ↑(ASQCI.H2C.Ntot EB EA J Dl w m)) =O[Filter.atTop] fun m => 2 ^ m * (↑m + Real.log ↑m)) ∧
      ∀ (m : ℕ),
        2 ≤ m →
          ∃ D,
            ∀ d ≥ D,
              ∀ (P : ASQCI.Setting (ASQCI.H2C.Cfg m)) [inst : Nontrivial (ASQCI.H2C.Cfg m)] (c : ℝ),
                ASQCI.Setting.H P = ASQCI.H2C.Mol.HChain ASQCI.H2C.Mol.sto3gH ASQCI.H2C.Mol.dsH2 d m + ↑c • 1 →
                  ∀ (Λ : ℝ) (R : ASQCI.Adapt.Run P (ASQCI.H2C.pool m) Λ (ASQCI.H2C.psiInit EB EA J m) m),
                    ASQCI.Adapt.Run.C R 0 = 1 →
                      ASQCI.H2C.GlobalOpt R →
                        ∀ (M : ASQCI.Shots.ShotModel (ASQCI.H2C.Cfg m) (Fin (m + 1))),
                          (∀ (i : Fin (m + 1)) (z : ASQCI.H2C.Cfg m),
                              ASQCI.Shots.ShotModel.P M i (some z) =
                                ‖WithLp.ofLp ((ASQCI.Adapt.Run.C R ↑i) (ASQCI.H2C.psiInit EB EA J m)) z‖ ^ 2) →
                            (∀ (i : Fin (m + 1)), ASQCI.Shots.ShotModel.P M i none = 0) →
                              (ASQCI.Setting.width P *
                                    ASQCI.Shots.Mpool M (ASQCI.H2C.alloc EB EA J Dl w m) (ASQCI.H2C.S0 m)
                                      (ASQCI.Setting.mu P) <
                                  ASQCI.Setting.gap P *
                                    Finset.inf' Finset.univ ⋯ fun j =>
                                      ∑ z ∈ (ASQCI.H2C.S0 m)ᶜ,
                                        ASQCI.Setting.mu P z *
                                          (1 - ASQCI.Shots.q M j z) ^ ∑ i, ASQCI.H2C.alloc EB EA J Dl w m i) ∧
                                (ASQCI.Shots.expect M (ASQCI.H2C.alloc EB EA J Dl w m) fun ω =>
                                    ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained (ASQCI.H2C.S0 m) ω)) <
                                  Finset.inf' Finset.univ ⋯ fun j =>
                                    ASQCI.Shots.expect (ASQCI.Shots.ShotModel.single M j)
                                      (fun x => ∑ i, ASQCI.H2C.alloc EB EA J Dl w m i) fun ω =>
                                      ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained (ASQCI.H2C.S0 m) ω)
```

### `Paper.Proposition_2_corollary2` — advantage condition and conclusion of Corollary 2 (ASQD part)
`ASQCI.H2C.Mol.prop2_sto3g_asqd`, proved at [`Common/ASQCI/H2C/Mol/Proposition2.lean` line 158](../Common/ASQCI/H2C/Mol/Proposition2.lean#L158)

```lean
@ASQCI.H2C.Mol.prop2_sto3g_asqd : ∀ {EB EA J Dl w : ℝ},
  ASQCI.H2C.H2Chem (ASQCI.H2C.Mol.hIso ASQCI.H2C.Mol.sto3gH ASQCI.H2C.Mol.dsH2) EB EA J Dl w →
    ∀ (m : ℕ),
      2 ≤ m →
        ∃ D,
          ∀ d ≥ D,
            ∀ (P : ASQCI.Setting (ASQCI.H2C.Cfg m)) [inst : Nontrivial (ASQCI.H2C.Cfg m)] (c : ℝ),
              ASQCI.Setting.H P = ASQCI.H2C.Mol.HChain ASQCI.H2C.Mol.sto3gH ASQCI.H2C.Mol.dsH2 d m + ↑c • 1 →
                ∀ (Λ : ℝ) (R : ASQCI.Adapt.Run P (ASQCI.H2C.pool m) Λ (ASQCI.H2C.psiInit EB EA J m) m),
                  ASQCI.Adapt.Run.C R 0 = 1 →
                    ASQCI.H2C.GlobalOpt R →
                      ∀ (M : ASQCI.Shots.ShotModel (ASQCI.H2C.Cfg m) (Fin (m + 1))),
                        (∀ (i : Fin (m + 1)) (z : ASQCI.H2C.Cfg m),
                            ASQCI.Shots.ShotModel.P M i (some z) =
                              ‖WithLp.ofLp ((ASQCI.Adapt.Run.C R ↑i) (ASQCI.H2C.psiInit EB EA J m)) z‖ ^ 2) →
                          (∀ (i : Fin (m + 1)), ASQCI.Shots.ShotModel.P M i none = 0) →
                            ∀ {Ωr : Type} [inst_1 : Fintype Ωr] (πr : ASQCI.Advantage.Corollary2.FinProb Ωr)
                              (A :
                                ASQCI.Advantage.Recovery.Scheme (ASQCI.H2C.Cfg m) (ASQCI.H2C.alloc EB EA J Dl w m)
                                  (ASQCI.H2C.S0 m) Ωr)
                              {Ωs : Fin (m + 1) → Type} [inst_2 : (j : Fin (m + 1)) → Fintype (Ωs j)]
                              (πs : (j : Fin (m + 1)) → ASQCI.Advantage.Corollary2.FinProb (Ωs j))
                              (Bs :
                                (j : Fin (m + 1)) →
                                  ASQCI.Advantage.Recovery.Scheme (ASQCI.H2C.Cfg m)
                                    (fun x => ∑ i, ASQCI.H2C.alloc EB EA J Dl w m i) (ASQCI.H2C.S0 m) (Ωs j)),
                              ((ASQCI.Setting.width P *
                                    ASQCI.Advantage.Corollary2.Momit P
                                      (ASQCI.Advantage.Recovery.joint M (ASQCI.H2C.alloc EB EA J Dl w m) πr) fun x =>
                                      ASQCI.Advantage.Recovery.Scheme.set A (Prod.fst x) (Prod.snd x)) <
                                  ASQCI.Setting.gap P *
                                    Finset.inf' Finset.univ ⋯ fun j =>
                                      ASQCI.Advantage.Corollary2.Momit P
                                        (ASQCI.Advantage.Recovery.joint (ASQCI.Shots.ShotModel.single M j)
                                          (fun x => ∑ i, ASQCI.H2C.alloc EB EA J Dl w m i) (πs j))
                                        fun x => ASQCI.Advantage.Recovery.Scheme.set (Bs j) (Prod.fst x) (Prod.snd x)) ∧
                                (ASQCI.Advantage.Corollary2.FinProb.E
                                    (ASQCI.Advantage.Recovery.joint M (ASQCI.H2C.alloc EB EA J Dl w m) πr) fun x =>
                                    ASQCI.ES (ASQCI.Setting.H P)
                                      (ASQCI.Advantage.Recovery.Scheme.set A (Prod.fst x) (Prod.snd x))) <
                                  Finset.inf' Finset.univ ⋯ fun j =>
                                    ASQCI.Advantage.Corollary2.FinProb.E
                                      (ASQCI.Advantage.Recovery.joint (ASQCI.Shots.ShotModel.single M j)
                                        (fun x => ∑ i, ASQCI.H2C.alloc EB EA J Dl w m i) (πs j))
                                      fun x =>
                                      ASQCI.ES (ASQCI.Setting.H P)
                                        (ASQCI.Advantage.Recovery.Scheme.set (Bs j) (Prod.fst x) (Prod.snd x))
```
