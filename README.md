# All-Order Gowers Uniformity, Nonclassical Polynomial-Phase Disjointness, and $k$-Point Chowla for the Möbius Function over $\mathbb{F}_{2^a}[T]$

[![Verify Lean 4 & Python Certificates](https://github.com/l-tinuviel/gowers-mobius-char2/actions/workflows/verify.yml/badge.svg)](https://github.com/l-tinuviel/gowers-mobius-char2/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24847649.svg)](https://doi.org/10.5281/zenodo.24847649)

**Machine-checked Lean 4 core (22 universal theorems, zero `sorry`, zero external dependencies) + LaTeX research draft + zero-dependency Python 3 verification suite.**

---

## Transparency & Verification Scope Disclosure

This repository is published openly as an **AI-assisted mathematical research draft** (not submitted to arXiv without human specialist verification):

- **Role & Process:** The research agenda, problem selection, multi-round iterative steering, and verification workflow were orchestrated by [`l-tinuviel`](https://github.com/l-tinuviel) (non-math background). The mathematical proofs, adversarial referee revisions, LaTeX manuscript, Python verification script, and Lean 4 formalizations were produced with LLM agents.
- **What is 100% Machine-Verified (No Trust Needed):** All **22 algebraic, combinatorial, and structural theorems** in [`lean/`](lean/) compile cleanly in **Lean 4.36.0** (`lake build`, zero external dependencies, **zero `sorry`**, **zero custom axioms** — audited via `lake env lean AxiomCheck.lean` and GitHub Actions CI).
- **What Invites Human Peer Review:** The analytic number theory arguments in `main.tex` / `main.pdf` (Berlekamp discriminant lifting, sieve exceptional-fiber estimates, Artin–Schreier Weil completion, and asymptotic transfers) have passed automated adversarial referee auditing and finite numerical checks (`verify_paper_A.py`), but have **not yet been line-by-line verified by a human analytic number theorist**. Critiques, bug reports, and further Lean 4 formalizations are warmly welcomed!

---

## Lean 4 Machine-Checked Theorems (`lean/GowersMobius/`)

All core algebraic and combinatorial pillars of the manuscript are formalized in pure Lean 4 (builds from scratch in ~3 seconds with `lake build`):

| Module | Paper Reference | Machine-Verified Theorems (Zero `sorry`) |
|---|---|---|
| [`Algebra.lean`](lean/GowersMobius/Algebra.lean) | Core foundation | Self-contained `AbGroup`, `CRing`, `ExpTwo`, finite `listSum`, exact integer Cauchy–Schwarz (`cauchy_schwarz_int`) and discrete Jensen (`sq_sum_le_length_mul_sum_sq`) |
| [`GowersSubgroup.lean`](lean/GowersMobius/GowersSubgroup.lean) | Lem 4.1, Sec 6 | `sum_pair_full_group`, `sum_sq_subgroup_avg`, `single_step_subgroup_domination`, **`gowers_subgroup_domination`** (full all-order Gowers $U^k$ subgroup domination for all finite abelian $G$, subgroups $H \le G$, orders $k \ge 0$), `u3_n4_rational_chain` ($155/8192 < 87/2048 < 53/512 < 9/32$) |
| [`NonclassicalPhase.lean`](lean/GowersMobius/NonclassicalPhase.lean) | Lem 4.2, Thm 1.3 | `hasAddDegLe_iterDiff`, `affine_hom_of_deg_le_one`, **`nonclassical_phase_reduces_to_two_torsion`** (every degree-$\le s$ nonclassical phase on an exponent-2 group reduces after $\max(1, s-1)$ differences to an affine homomorphism with $2$-torsion linear part), `single_bit_z4_deg_two` ($i^b$ has exact additive degree $2$) |
| [`Char2Algebra.lean`](lean/GowersMobius/Char2Algebra.lean) | Sec 2, Lem 3.1, Cor 1.5 | `recombine_even_odd`, `derivChar2_eq_oddPart_sq` ($G' = V(T^2)$), `frob_sq_add`, `polyFrobSq_add` ($H_b$ is an additive subgroup), `polyMul_self_eq_polyFrobSq`, `oddPart_add_square`, `char2_square_mod_pi_sq` ($(R+\pi W)^2 = R^2 + \pi^2 W^2$), **`common_kernel_gcd_reduction`** (exact $k$-point Lemma 3.1) |
| [`SignPatternsAndGram.lean`](lean/GowersMobius/SignPatternsAndGram.lean) | Cor 1.5, Lem 5.1, Sec 6 | **`signIndicatorProd_exact`** (exact $2^k$ sign-pattern Walsh inversion), **`gram_schur_inequality`** (universal Gram/Schur operator norm bound $\sum_h \langle w, u_h \rangle^2 \le (D + (J-1)B)\|w\|_2^2$), `bw_linearity_obstruction_product` |

---

## Repository Contents

- `lean/` — Standalone pure Lean 4.36.0 verification library (`lakefile.toml`, `lean-toolchain`, `GowersMobius.lean`, `GowersMobius/*.lean`, `AxiomCheck.lean`).
- `main.tex` — Complete `amsart` LaTeX manuscript (single-file, embedded bibliography).
- `main.pdf` — Compiled PDF generated via `pdflatex`.
- `verify_paper_A.py` — Standalone Python 3 verification suite (standard library only) confirming all 6 finite computational checks cited in Section 6.
- `.github/workflows/verify.yml` — Continuous integration verifying Lean 4 build, zero-`sorry` / axiom audit, and Python suite on every push.

---

## Quick Verification Commands

```bash
# 1. Machine-verify all 22 Lean 4 theorems & audit axioms (requires Lean 4 / elan)
cd lean
lake build
lake env lean AxiomCheck.lean

# 2. Run all 6 finite Python verification suites (zero external packages)
cd ..
python3 verify_paper_A.py

# 3. Rebuild PDF from LaTeX source
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## License

- Lean 4 code and Python verification script: **MIT License** (reusable freely with attribution).
- Research manuscript (`main.tex`, `main.pdf`): **CC BY 4.0** (attribution required).
