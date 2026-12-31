# Erdős Problem 859 — Density Bounds for Divisor-Sum Representable Integers (Lean 4)

## 1. Mathematical Statement

This repository provides a unified Lean 4 / Mathlib formalization of two known density theorems for `DivisorSumSet t` (integers $n$ for which $t$ is a sum of distinct divisors of $n$) from `FormalConjectures/ErdosProblems/859.lean`:

1. `Erdos859.erdos_859.variants.positive_density`: For every $t \in \mathbb{N}$, `DivisorSumSet t` has strictly positive asymptotic density.
2. `Erdos859.erdos_859.variants.erdos_upper_lower_bounds`: There exist constants $c_3, c_4 > 0$ such that for all sufficiently large $t$ (`∀ᶠ t in atTop`), the density $d_t$ of `DivisorSumSet t` satisfies $(\log t)^{-c_3} < d_t < (\log t)^{-c_4}$.

## 2. Background and Significance

Erdős Problem 859 asks whether the natural density $d_t$ of integers $n$ having a subset of divisors summing to $t$ is asymptotic to $c_1 / (\log t)^{c_2}$. Both theorems share the exact same definitions (`Set.partialDensity`, `Set.HasDensity`, `Set.HasPosDensity`, `Erdos859.DivisorSumSet`) from `FormalConjectures/ErdosProblems/859.lean`, establishing first that $d_t > 0$ for all $t$ and then Erdős's two-sided polylogarithmic decay bounds.

## 3. Scope and Limitations

This repository formalizes the two known variant theorems listed above (both `EXACT` matches to upstream). The upper/lower bound holds for all sufficiently large $t$ (`∀ᶠ t in atTop`). It does not resolve the open asymptotic equivalence conjecture $d_t \sim c_1 / (\log t)^{c_2}$.

## 4. Proof Overview

- `Solution/Defs.lean`: Shared definitions `Set.partialDensity`, `Set.HasDensity`, `Set.HasPosDensity`, and `Erdos859.DivisorSumSet`.
- `Solution/PositiveDensity.lean`: Establishes `positive_density` via multiplicative closure / congruence classes of integers divisible by a fixed witness.
- `Solution/UpperLowerBounds.lean`: Formalizes Erdős's polylogarithmic upper and lower bounds on $d_t$ for sufficiently large $t$.

## 5. Formalization Contributions

- Formalization of 2 known theorems from `FormalConjectures/ErdosProblems/859.lean` in Lean 4.36.0 / Mathlib within a single cohesive package sharing unified definitions in `Solution/Defs.lean`.
- Zero `sorry` in `Solution` (`Challenge.lean` intentionally retains `sorry` placeholders for comparator verification) and dependence strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 6. Relationship to Prior Work

Consolidates the following prior standalone repositories (pinned to their exact commit SHAs) prior to Palomar registration:

- [https://github.com/dumbjack/erdos-859-divisor-sum-density-lean/tree/b0948fb52a847f2a0ee7f112d4b92680e20c4135](https://github.com/dumbjack/erdos-859-divisor-sum-density-lean/tree/b0948fb52a847f2a0ee7f112d4b92680e20c4135) — Consolidated into unified repository erdos-859-divisor-sum-density-suite-lean.
- [https://github.com/dumbjack/erdos-859-positive-density-lean/tree/78f304b2715c76d02b79635bef46c3addd1f657f](https://github.com/dumbjack/erdos-859-positive-density-lean/tree/78f304b2715c76d02b79635bef46c3addd1f657f) — Consolidated into unified repository erdos-859-divisor-sum-density-suite-lean.

## 7. Upstream Alignment

All target theorems are verified against `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/859.lean` at commit `384a0d0e79b08027ae992a3feda8fa75c794806a`):

| Theorem | Upstream Source | Alignment | Proof Status |
| --- | --- | --- | --- |
| `Erdos859.erdos_859.variants.erdos_upper_lower_bounds` | `FormalConjectures/ErdosProblems/859.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |
| `Erdos859.erdos_859.variants.positive_density` | `FormalConjectures/ErdosProblems/859.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |

## 8. Verification

- Local build: `lake build Challenge Solution` passes with 0 errors and 0 warnings (`0 sorry` in `Solution`; `Challenge.lean` intentionally retains `sorry` placeholders for comparator verification).
- Standalone re-compilation (`lake env lean -o`), `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), and `Challenge.lean <-> Solution.lean` `pp.all` parity checks all pass.
- Official Palomar Preflight: triggered via `.github/workflows/palomar-preflight.yml` (pending official verification upon push to `main`).

## 9. Reproduction

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover-community/mathlib4`)

```bash
lake build Challenge Solution
```

## 10. Authorship and AI Disclosure

- **Author & Responsible Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

- Paul Erdős, *Some extremal problems in combinatorial number theory*, Mathematical Essays Dedicated to A. J. Macintyre, Ohio University Press (1970), pp. 123-133. Proves existence of the natural density d_t of integers whose distinct divisors can sum to t and establishes polylogarithmic bounds (log t)^{-c_3} < d_t < (log t)^{-c_4} for sufficiently large t. Target theorems in this unified bundle: Erdos859.erdos_859.variants.erdos_upper_lower_bounds, Erdos859.erdos_859.variants.positive_density.
- **google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/859.lean)**: https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/859.lean. Source of target statements: Erdos859.erdos_859.variants.erdos_upper_lower_bounds, Erdos859.erdos_859.variants.positive_density.
- **License**: Apache-2.0 (`LICENSE`). Upstream problem statements and vendored definitions retain their original Apache-2.0 copyright notice (`The Formal Conjectures Authors`).
