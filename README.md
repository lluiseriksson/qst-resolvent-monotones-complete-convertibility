# Complete Scalar Resolvent Characterization, Closed-Form Qutrit Boundaries, and Quantum-Coherence Advantage Beyond Blackwell Majorization in Quantum-State Texture

**Author:** Lluis Eriksson  
**Target Reference:** Jose Alfredo de Leon, *State convertibility in quantum-state texture from a general form of free operations* ([arXiv:2611.34865v1](https://arxiv.org/abs/2611.34865v1))  
**Licenses:** Code, Lean 4 proofs, and verification certificates under `MIT`; manuscript and figures under `CC-BY-4.0`.

## Summary of Main Results

1. **Theorem 1 (Complete Scalar Resolvent Characterization in Arbitrary Dimension $D \ge 2$):**
   - Proves via a self-contained simultaneous-congruence-diagonalization Sylvester duality proof that deterministic QST convertibility $\rho \longrightarrow \sigma$ holds **if and only if** $c_\lambda(\sigma) \ge c_\lambda(\rho)$ for all $\lambda \in (0,\infty)$, where $c_\lambda(\rho) := p - x^\dagger(R + \lambda I_{D-1})^{-1}x = \langle f_1|(\rho+\lambda I_D)^{-1}|f_1\rangle^{-1} - \lambda$, equivalently $\|\sigma - t f_1\|_1 \le \|\rho - t f_1\|_1$ for all $t \ge 0$.
   - Eliminates the $(D-1)^2$-variable complex SDP of de Leon Corollary 4 completely: every strictly separating witness admits a positive perturbation splitting into a $c_\infty$ term plus at most $D-1$ finite resolvent evaluations, reducing convertibility to nonnegativity of a single univariate polynomial of degree at most $2D - 2$ on $(0,\infty)$.
2. **Theorem 2 (Exact Closed-Form Qutrit Boundaries — Zero SDPs):**
   - Derives the exact $C^1$-matched two-regime square-root boundary for all rank-$1$-coherence states in arbitrary dimension $D \ge 2$, achieved by an explicit rank-$1$ contraction $T^*$.
   - Provides an instant rational scalar obstruction $c_{3/20}(\sigma) - c_{3/20}(\rho) = -3/50 < 0$ on de Leon's Section V.D counterexample (Eq. (64)) and replaces de Leon's entire Fig. 3 numerical SDP reachability curves for $\sigma_\varepsilon(q, r)$ with an exact algebraic formula (matching CLARABEL SDPs to $< 5\times 10^{-9}$).
3. **Theorem 3 (Strict Quantum Advantage Beyond Spectral-Measure Blackwell Dominance & Sharp Kraus Rank):**
   - Constructs a full-rank, purely rational qutrit pair $(\rho,\sigma)$ with an explicit $4$-Kraus QST channel ($T = \operatorname{diag}(1,0)$, strictly positive remainder) where $\rho \longrightarrow \sigma$ holds strictly yet spectral-measure Blackwell (convex-decreasing) dominance is violated by $+21/1250$ at $t = 7/25$.
   - Proves the exact Kraus rank $1 + r_T\max(1, r_\Delta)$ with sharp boundary ceiling $D$ for rank-$\le 1$ remainders (saving $(D-1)^2$ Kraus operators over de Leon Corollary 3's $1 + D(D-1)$) and the exact free-state dilution scaling law $c_\lambda((1-\alpha)\sigma + \alpha f_1) = \alpha + (1-\alpha)c_{\lambda/(1-\alpha)}(\sigma)$.

## Reproducibility

```bash
cd lean && lake build
python verification/verify_all.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```
