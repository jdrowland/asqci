# Proposition 1 (advantage for the star Hamiltonian family)

## Paper statement (authoritative)

**The LaTeX below is the paper's statement, the authoritative text of the result.** It is copied verbatim from the manuscript's LaTeX source (the environment containing `\label{prop:star-pooling-advantage}`), with commented-out lines omitted. Lean checks the formal statement printed further below; ASSUMPTIONS.md records how the two correspond. Any paraphrase elsewhere (README, Lean docstrings) is informal. The SHA-256 of the block (UTF-8, lines joined by newlines, no trailing newline) is:

`sha256: 009abaefd08979b80fa0941cc1ffaed399ee7c3512b1cc18010556254fe450dc`

```latex
\begin{proposition}[Advantage for the star Hamiltonian family]
\label{prop:star-pooling-advantage}
For every $n \ge 3$, taking the initial state $|\psi_0\rangle = |z_0\rangle$ and initial set
$\mathcal{S}_0 = \{|z_0\rangle\}$, there exists an ADAPT generator pool $\mathcal{A}$ and a shot allocation strategy $N_j$ such that, when each optimization in Algorithm~\ref{alg:adapt} returns a global minimizer, the Hamiltonian defined by~\eqref{eqn:star-family} satisfies the advantage conditions of Theorem~\ref{thm:adapt-qsci-advantage} and Corollary~\ref{thm:adapt-sqd-advantage}, specifically
\begin{equation} \label{eqn:star-advantage-certificate}
    \frac{W M_{\mathrm{pool}}}
    {\Delta\min_{1\le j\le p}M_j^{\mathrm{single}}}
    \le\frac{1}{2}.
\end{equation}
\end{proposition}
```

## Lean statement(s)

Printed by Lean (`#check`) from the compiled library, so this is exactly what was proved. Hypotheses that are not in the paper statement are explained in ASSUMPTIONS.md.

### `Paper.Proposition_1` — certificate ratio ≤ 1/2 and the expected-energy advantage (Theorem 2 part)
`ASQCI.StarProp1.prop1`, proved at [`Common/ASQCI/Star/Prop1.lean` line 244](../Common/ASQCI/Star/Prop1.lean#L244)

```lean
@ASQCI.StarProp1.prop1 : ∀ {p : ℕ} {σ : Fin p → ASQCI.StarModel.Cfg p → ℝ},
  ASQCI.StarModel.SignOK σ →
    2 ≤ p →
      ∀ (P : ASQCI.Setting (ASQCI.StarModel.Cfg p)),
        ASQCI.Setting.H P = ASQCI.StarModel.starH σ →
          ∀ (M : ASQCI.Shots.ShotModel (ASQCI.StarModel.Cfg p) (Fin p)) (s : ℕ → ℕ → ℝ) (sel : ℕ → ℕ × ℕ),
            s 0 = ASQCI.StarAdapt.e0 →
              (∀ j < p,
                  Prod.fst (sel j) < Prod.snd (sel j) ∧
                    Prod.snd (sel j) ≤ p ∧
                      ∀ (i k : ℕ),
                        i < k →
                          k ≤ p →
                            |ASQCI.StarAdapt.grad p i k (s j)| ≤
                              |ASQCI.StarAdapt.grad p (Prod.fst (sel j)) (Prod.snd (sel j)) (s j)|) →
                (∀ j < p, ASQCI.StarAdapt.IsGlobalOpt p sel (j + 1) (s (j + 1))) →
                  (∀ (j ℓ : Fin p), ASQCI.Shots.q M j (ASQCI.StarModel.eL ℓ) = s (↑j + 1) (↑ℓ + 1) ^ 2) →
                    (∀ (j : Fin p) (z : ASQCI.StarModel.Cfg p), ASQCI.StarModel.Qn z ≠ 1 → ASQCI.Shots.q M j z = 0) →
                      ∀ (N : ℕ),
                        2560 * ↑p ^ 2 * Real.log (8192 * ↑p ^ 5) ≤ ↑N →
                          (ASQCI.Setting.width P ≤ 8 * ↑p ^ 3 ∧ 1 ≤ ASQCI.Setting.gap P) ∧
                            (∀ (j : Fin p),
                                0 <
                                    ∑ z ∈ {ASQCI.StarModel.e0}ᶜ,
                                      ASQCI.Setting.mu P z * (1 - ASQCI.Shots.q M j z) ^ (p * N) ∧
                                  ASQCI.Setting.width P *
                                      ASQCI.Shots.Mpool M (fun x => N) {ASQCI.StarModel.e0} (ASQCI.Setting.mu P) ≤
                                    1 / 2 *
                                      (ASQCI.Setting.gap P *
                                        ∑ z ∈ {ASQCI.StarModel.e0}ᶜ,
                                          ASQCI.Setting.mu P z * (1 - ASQCI.Shots.q M j z) ^ (p * N))) ∧
                              ∀ (j : Fin p),
                                (ASQCI.Shots.expect M (fun x => N) fun ω =>
                                    ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained {ASQCI.StarModel.e0} ω)) <
                                  ASQCI.Shots.expect (ASQCI.Shots.ShotModel.single M j) (fun x => p * N) fun ω =>
                                    ASQCI.ES (ASQCI.Setting.H P) (ASQCI.Shots.retained {ASQCI.StarModel.e0} ω)
```

### `Paper.Proposition_1_corollary2` — advantage condition and conclusion of Corollary 2 (ASQD part)
`ASQCI.StarProp1.prop1_asqd`, proved at [`Common/ASQCI/Star/Prop1ASQD.lean` line 15](../Common/ASQCI/Star/Prop1ASQD.lean#L15)

```lean
@ASQCI.StarProp1.prop1_asqd : ∀ {p : ℕ} {σ : Fin p → ASQCI.StarModel.Cfg p → ℝ},
  ASQCI.StarModel.SignOK σ →
    ∀ (hp : 2 ≤ p) (P : ASQCI.Setting (ASQCI.StarModel.Cfg p)),
      ASQCI.Setting.H P = ASQCI.StarModel.starH σ →
        ∀ (M : ASQCI.Shots.ShotModel (ASQCI.StarModel.Cfg p) (Fin p)) (s : ℕ → ℕ → ℝ) (sel : ℕ → ℕ × ℕ),
          s 0 = ASQCI.StarAdapt.e0 →
            (∀ j < p,
                Prod.fst (sel j) < Prod.snd (sel j) ∧
                  Prod.snd (sel j) ≤ p ∧
                    ∀ (i k : ℕ),
                      i < k →
                        k ≤ p →
                          |ASQCI.StarAdapt.grad p i k (s j)| ≤
                            |ASQCI.StarAdapt.grad p (Prod.fst (sel j)) (Prod.snd (sel j)) (s j)|) →
              (∀ j < p, ASQCI.StarAdapt.IsGlobalOpt p sel (j + 1) (s (j + 1))) →
                (∀ (j ℓ : Fin p), ASQCI.Shots.q M j (ASQCI.StarModel.eL ℓ) = s (↑j + 1) (↑ℓ + 1) ^ 2) →
                  (∀ (j : Fin p) (z : ASQCI.StarModel.Cfg p), ASQCI.StarModel.Qn z ≠ 1 → ASQCI.Shots.q M j z = 0) →
                    (∀ (j : Fin p), ASQCI.Shots.ShotModel.P M j none = 0) →
                      ∀ (N : ℕ),
                        2560 * ↑p ^ 2 * Real.log (8192 * ↑p ^ 5) ≤ ↑N →
                          ∀ {Ωr : Type} [inst : Fintype Ωr] (πr : ASQCI.Advantage.Corollary2.FinProb Ωr)
                            (A :
                              ASQCI.Advantage.Recovery.Scheme (ASQCI.StarModel.Cfg p) (fun x => N) {ASQCI.StarModel.e0}
                                Ωr)
                            {Ωs : Fin p → Type} [inst_1 : (j : Fin p) → Fintype (Ωs j)]
                            (πs : (j : Fin p) → ASQCI.Advantage.Corollary2.FinProb (Ωs j))
                            (B :
                              (j : Fin p) →
                                ASQCI.Advantage.Recovery.Scheme (ASQCI.StarModel.Cfg p) (fun x => ∑ _i, N)
                                  {ASQCI.StarModel.e0} (Ωs j)),
                            ((ASQCI.Setting.width P *
                                  ASQCI.Advantage.Corollary2.Momit P (ASQCI.Advantage.Recovery.joint M (fun x => N) πr)
                                    fun x => ASQCI.Advantage.Recovery.Scheme.set A (Prod.fst x) (Prod.snd x)) <
                                ASQCI.Setting.gap P *
                                  Finset.inf' Finset.univ ⋯ fun j =>
                                    ASQCI.Advantage.Corollary2.Momit P
                                      (ASQCI.Advantage.Recovery.joint (ASQCI.Shots.ShotModel.single M j)
                                        (fun x => ∑ _i, N) (πs j))
                                      fun x => ASQCI.Advantage.Recovery.Scheme.set (B j) (Prod.fst x) (Prod.snd x)) ∧
                              (ASQCI.Advantage.Corollary2.FinProb.E (ASQCI.Advantage.Recovery.joint M (fun x => N) πr)
                                  fun x =>
                                  ASQCI.ES (ASQCI.Setting.H P)
                                    (ASQCI.Advantage.Recovery.Scheme.set A (Prod.fst x) (Prod.snd x))) <
                                Finset.inf' Finset.univ ⋯ fun j =>
                                  ASQCI.Advantage.Corollary2.FinProb.E
                                    (ASQCI.Advantage.Recovery.joint (ASQCI.Shots.ShotModel.single M j)
                                      (fun x => ∑ _i, N) (πs j))
                                    fun x =>
                                    ASQCI.ES (ASQCI.Setting.H P)
                                      (ASQCI.Advantage.Recovery.Scheme.set (B j) (Prod.fst x) (Prod.snd x))
```
