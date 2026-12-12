# Chen–Lih–Wu equitable coloring

[![Lean verification](https://github.com/formal-proofs/chen-lih-wu-equitable-coloring/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/formal-proofs/chen-lih-wu-equitable-coloring/actions/workflows/lean.yml)
[![arXiv](https://img.shields.io/badge/arXiv-555555?logo=arxiv&logoColor=white)][paper]

This repository contains a formalized proof of the Chen–Lih–Wu conjecture in Lean 4.

[Formal statement](src/Comparator.lean#L70) · [Proof](src/Certificate.lean) · [Axiom check](src/Verify.lean) · [Paper][paper]

## Statement

A proper coloring is *equitable* if the sizes of any two color classes differ by at most one.

> **Theorem.** Let $k \ge 3$ be an integer. Every finite connected simple graph of
> maximum degree at most $k$ admits an equitable $k$-coloring, except for
> $K_{k+1}$ and, when $k$ is odd, $K_{k,k}$.

## Verification

With [Elan](https://github.com/leanprover/elan) installed, run the following
commands from the repository root to verify `ChenLihWu.equitable_coloring`
and check its axioms.

```sh
lake exe cache get
lake build
```

## Citation

```bibtex
@misc{choiSieniawskiEquitableColoring,
  author        = {Ilkyoo Choi and Kamil Sieniawski},
  title         = {A proof of the {Chen--Lih--Wu} conjecture on equitable coloring},
  year          = {2026},
  eprint        = {2612.18726},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  url           = {https://arxiv.org/abs/2612.18726}
}
```

[paper]: https://arxiv.org/abs/2612.18726
