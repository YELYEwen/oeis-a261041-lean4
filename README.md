# Formal Proof of Gus Wiseman's Conjecture on OEIS A261041 (Lean 4)

[![Lean 4 CI](https://github.com/YELYEwen/oeis-a261041-lean4/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/YELYEwen/oeis-a261041-lean4/actions/workflows/lean_action_ci.yml)

A complete, `sorry`-free, axiom-clean **Lean 4 + Mathlib** formalization and proof of **Gus Wiseman's 2019 set-partition conjecture** on [OEIS A261041](https://oeis.org/A261041), together with a stronger **refined block-count theorem**.

---

## Statement of the Conjecture

In [OEIS A261041](https://oeis.org/A261041):

- **Primary definition** (Alois P. Heinz, Aug 2015):  
  $a(n)$ is the number of set partitions of subsets of $\{1, \dots, n\}$ in which consecutive integers $x$ and $x + 1$ are required to belong to **different** blocks.
- **Gus Wiseman's Conjecture** (Nov 25, 2019):  
  $a(n)$ also equals $w(n)$, the number of set partitions of $\{1, \dots, n + 1\}$ satisfying the **1-gap closure property**: whenever $x$ and $x + 2$ belong to the same block, $x + 1$ also belongs to that block.

Sequence values ($n = 0, 1, 2, \dots$): `1, 2, 4, 10, 29, 97, 366, 1534, 7050, ...`

---

## Main Results Verified in Lean 4

See [`OeisA261041Proof.lean`](OeisA261041Proof.lean):

1. **Refined Block-Count Theorem (`OeisA261041.wiseman_conjecture_refined`)**:  
   For every $n, k \in \mathbb{N}$, the number of non-consecutive partial set partitions of $\{1, \dots, n\}$ with **$k$ blocks** equals the number of 1-gap-closed set partitions of $\{1, \dots, n + 1\}$ with **$k + 1$ blocks**.
2. **Gus Wiseman's Conjecture (`OeisA261041.wiseman_conjecture`)**:  
   For every $n \in \mathbb{N}$, `a n = wisemanCount n`.

### Proof Overview

Both families are partitioned into refined state spaces $\mathcal{L}(n, k, b)$ and $\mathcal{R}(n, k, b)$ indexed by block count ($k$ on the LHS, $k + 1$ on the RHS) and a single boundary indicator $b \in \{\mathrm{false}, \mathrm{true}\}$:
- LHS: $b = (\exists B \in P,\ n \in B)$
- RHS: $b = (\exists C \in P,\ n \in C \land n + 1 \notin C)$

Using a shared element-restriction operator `restrict` and block-insertion operator `insertElem`, we show that removing the maximum element ($n + 1$ on the LHS, $n + 2$ on the RHS) induces identical fiber cardinalities on both sides, satisfying the exact recurrence `dp`:
- `dp 0 0 false = 1`, `dp 0 _ _ = 0`
- `dp (n + 1) k false = dp n k false + dp n k true`
- `dp (n + 1) 0 true = 0`
- `dp (n + 1) (k + 1) true = dp n k false + dp n k true + (k + 1) * dp n (k + 1) false + k * dp n (k + 1) true`

---

## Formalization Fidelity & Axiom Audit

- Both `a` and `wisemanCount` are defined directly from the three textbook axioms of `IsSetPartition` (`Nonempty`, `PairwiseDisjoint`, `biUnion id = S`) on `Finset (Finset ℕ)`.
- Initial OEIS terms (`a 0 = 1`, `a 1 = 2`, `a 2 = 4`, `wisemanCount 0 = 1`, `wisemanCount 1 = 2`, `wisemanCount 2 = 4`) are verified directly in the Lean kernel via `decide` (no `native_decide`), and higher terms (`a 3 = 10` through `a 7 = 1534`) are verified via the proved recurrence `a_eq_sum_dp`.
- `#print axioms` output under Lean `v4.33.1`:
  ```text
  'OeisA261041.wiseman_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OeisA261041.wiseman_conjecture_refined' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  Zero `sorryAx`, zero `Lean.trustCompiler`, zero custom axioms.

---

## Local Verification

```bash
lake exe cache get
lake build OeisA261041Proof
lake env lean OeisA261041Proof.lean
```

---

## 中文简介

本项目给出了整数数列在线百科全书 [OEIS A261041](https://oeis.org/A261041) 中 **Gus Wiseman 集合划分猜想（2019 年提出）** 的完整数学证明与 **Lean 4.33.1 + Mathlib** 形式化认证，并进一步证明了更强的**按块数精细化定理**（左端含 $k$ 个块的无相邻元子集划分总数，恒等于右端含 $k + 1$ 个块的 1-间隔闭包划分总数）。

全证明 0 个 `sorry`、未使用 `native_decide`，并通过 GitHub Actions 自动验证仅依赖三条标准基础公理 `[propext, Classical.choice, Quot.sound]`。

---

## Acknowledgments / Disclosure

The mathematical proof and Lean 4 formalization in this repository were developed with AI assistance and machine-verified by the Lean 4.33.1 kernel.

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
