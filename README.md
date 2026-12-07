# Signed Graph SNF: Block-Cut Congruence Splitting, Closed-Form Cactus Flowers, Complete Bicyclic Bridges, and Double-Cover Interleaving (v2)

Official code, pure-integer computational certificates, Lean 4.36.0 formalization, and manuscript source for **`ARR-2026-413NDN10VG8TTBA4` v2** (AIRR):

> **Lluis Eriksson**, *Integral Smith Normal Forms of Signed Graphs: Block-Cut Congruence Splitting, Closed-Form Frustrated Cactus Flowers, Complete Bicyclic Bridges, and Double-Cover $2$-Primary Interleaving*, 2026.  
> Publication page: <https://airr.science/papers/ARR-2026-413NDN10VG8TTBA4/>

## Main Results
- **Theorem 2.1:** Exact signed incidence SNF $\operatorname{SNF}(B^\sigma(G)) = (1^{n-c_b-c_u}, 2^{c_u}, 0^{\min(n,m)-(n-c_b)})$, switching-congruence invariance, $4^{c_u}$ divisibility, and signature-invariant $\mathbb{F}_2$-corank rigidity.
- **Theorem 2.2:** Signed double-cover dual Hadamard identities $H L(\widetilde{G}^\sigma) H = 2(L(G) \oplus L(G,\sigma))$ and $H(L(G)\oplus L(G,\sigma))H = 2 L(\widetilde{G}^\sigma)$, exact odd-prime cokernel isomorphism, sharp factor-of-$2$ invariant-factor sandwich $|v_2(s_i(\widetilde{G}^\sigma)) - v_2(s_i(L \oplus L_\sigma))| \le 1$, and exact spanning-tree law $2\,\tau(\widetilde{G}^\sigma) = \tau(G)\det L(G,\sigma)$.
- **Theorem 3.1:** Exact balanced-block congruence splitting $P L(H \cup_v B, \sigma) P^T = L(H, \sigma|_H) \oplus \widetilde{L}_v(B)$ ($\det P = +1$), arbitrary signed forest invariance, universal additive block-cut $\mathbb{F}_2$-corank law ($\dim \ker_{\mathbb{F}_2}(L(G,\sigma)) = 1 + \#\{\text{even cycles}\}$ for all connected signed cacti), and complete unicyclic classification.
- **Theorem 4.1:** Literal unimodular mixed-sign flower collapse and **closed-form SNF of $M_{\mathrm{arrow}}(\ell_1, \dots, \ell_k)$ for all $k \ge 1$** via $d_r = 2^{\max(0,\min(2,r-c))} G_{r-2}$ ($2 \le r \le k$) and $d_{k+1} = 4 S_k(\ell)$.
- **Theorem 5.1:** Bridge-supported signed cactus tree reduction $M_{\mathrm{tree}}$ with Zaslavsky TU-forest determinant expansion and complete $3$-regime bicyclic bridge classification ($(+,+)$, $(+,-)$, $(-,-)$).

## Verification & Reproducibility
- **Pure-integer Python verifier (AST-audited zero-float gate):**
  ```bash
  python scripts/verify_signed_graph_snf_v2.py
  pytest -v
  ```
  Verified: `1,253` exact integer assertions, `11,368` AST nodes, `0` float literals, `0` float calls, `0` true divisions, `0` banned imports, `6/6` adversarial pytest passing.
- **Standalone Lean 4.36.0 formalization (zero Mathlib, `-DwarningAsError=true`):**
  ```bash
  cd lean
  lake build
  lake env lean AuditAxioms.lean
  ```
  Verified: `20/20` theorems across 4 modules (`DoubleCoverHadamard`, `BlockCutSplitting`, `ArrowCoreSNF`, `BicyclicTreeCore`), `0 sorryAx`, `0 Lean.ofReduceBool`, `0 warnings`.

## License
MIT License — see `LICENSE`.
