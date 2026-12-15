# The Exact Hexagonal Joint Moment Body of Four Self-Adjoint Unitary Involutions, the $\mathrm{SU}(3)$ Spectral-Deltoid Identity, and Breaking the Two-Invariant 4D Lattice $\mathrm{SU}(3)$ Floor Barrier

Formal Lean 4.36.0 + zero-float exact rational ($\mathbb{Q}$) verification package for **M4 Paper #8** by **Lluis Eriksson**.

## Headline Results (All 4 Layers Machine-Checked)

1. **Theorem 1 (The Hexagon Theorem for $\mathbb{Z}_2^{*4}$):** For any four self-adjoint unitary involutions $T_0, T_1, T_2, T_3$ in any tracial $C^*$-algebra $(\mathcal{A}, \tau)$, the exact joint range of $(M_2(T), M_3(T))$ is identically the centrally symmetric rational hexagon
   $$\mathcal{H}_4 := \Bigl\{(x,y) \in \mathbb{R}^2 : |y| \le 1,\;\; |8x - 3y| \le \tfrac{17}{3},\;\; |11x - 3y| \le 8\Bigr\}$$
   with six extreme vertices $\pm(1,1)$, $\pm(\frac{7}{9}, \frac{5}{27})$, $\pm(\frac{1}{3}, -1)$ realized in $M_1, M_2, M_4, M_8$, Clifford twist symmetry $T_\mu \mapsto \gamma_\mu \otimes T_\mu$, and exact NC-SOS facet certificates (`CERT_H4_EDGE3`, 38 squares in `Full-4`; `CERT_H4_EDGE2`, 99 squares in `Full-5`, zero residual).
   - Resolves Open Problem 2 of `ARR-2026-6DN0P3P8QW8HK9N6`: $\alpha_{\max}^{\mathrm{U}(\infty)} = \frac{16}{9}$ exactly.
   - Strictly improves the parabolic ceiling of `ARR-2026-4PWK6H0XFB9BGSPA` on $(\frac{1}{3}, 1) \setminus \{\frac{7}{9}\}$.
   - Closes 100% of the rank-free two-invariant 4D $\mathrm{SU}(3)$ floor gap right to $-\frac{70{,}921}{6{,}912} \approx -10.260561$.
   - Lifts to every dimension $D \ge 4$.
2. **Theorem 2 (Exact $\mathrm{SU}(3)$ Spectral-Deltoid Identity):** For every $H \in \mathrm{SU}(3)$, $3(4 + 9h - h_2)$ is an exact sum of four integer-weighted squares in half-angle coordinates, proved at the matrix level directly in Lean 4 (`su3_matrix_deltoid_nonneg`), with exact `iff` equality at $\omega^{\pm 1} I_3$ and the conjugacy class of $\mathrm{diag}(-1,-1,1)$. The $\mathrm{U}(128)$ two-invariant barrier violates it by $B_H(\mathrm{U}(128)) = -\frac{37}{54} < 0$.
3. **Theorem 3 (Breaking the Two-Invariant Barrier to $> -10.10$):** Injecting $B_H \ge 0$ and $C_H := 1 + 2 M_3 \ge 0$ into a 166-square exact rational `Full-5 + Hex6` S-procedure certificate (`CERT_SU3_3INV`) yields an end-to-end matrix-level 4-cell proof (`four_cell_su3_matrix_floor_breaks_u128`, assuming only $U_{v,\mu} \in \mathrm{SU}(3)$) of the unconditional 4D discrete lattice $\mathrm{SU}(3)$ floor
   $$\frac{\Delta_4(\mathcal{U})}{|\Lambda|} \ge -\frac{235{,}611{,}720{,}179}{23{,}328{,}000{,}000} \approx -10.0999537 > -10.10,$$
   widening the 4D $\mathrm{SU}(3)$ vs $\mathrm{SU}(4)$ / even-$L$ $\mathrm{SU}(2)$ separation above $+6.49$.
4. **Theorem 4 (Sharp Three-Invariant $\mathrm{SU}(2)$ Obstruction Witness):** Explicit 1-parameter $\mathrm{SU}(2)$ 4-cell gauge field $U^{\mathrm{twist}}(c,s)$ attaining $F_4 < -10.0715$ at an exact $\mathbb{Q}[i]$ Pythagorean point ($B_H > 0, C_H > 0$) and $F_4 < -10.073$ at $B_H = C_H = 0$, bracketing the exact three-invariant theoretical limit inside $[-10.099954, -10.073]$.

## Verification Commands

```bash
# Layer 1: Zero-float exact rational verification (AST gate = (0, 0, 0))
python src/verify_zero_float.py

# Layer 2: Pytest verification suite
pytest -W error -v tests/

# Layer 3: Lean 4.36.0 kernel verification (7 modules, 42 audited theorems, 0 sorry, 0 native_decide, standard axioms only)
./lean/run_lean_checks.sh
```

## Scope Honesty

All theorems apply strictly to finite discrete lattice gauge configurations on $[0,1]^4$ and periodic hypercubic tori $(\mathbb{Z}/L)^D$, compact Lie group trace inequalities, and tracial operator algebras. No claims are made regarding continuum 4D Yang-Mills existence, scaling limits, or continuum mass gaps.

## License

MIT License. Copyright (c) 2026 Lluis Eriksson.
