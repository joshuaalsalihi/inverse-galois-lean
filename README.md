# The inverse Galois problem over ℚ, in Lean 4

Does every finite group occur, up to isomorphism, as the Galois group of a finite Galois
extension of ℚ? This is open. This repository holds the Lean 4 side of the
[Principia project on the inverse Galois problem](https://principia-math.com/projects/0e749f1aa758559aede940cf00c8d62b):
the open statement, exact frontier targets, and a small library of **classical** results,
kernel-checked.

Nothing here is new mathematics: every result in the library is a known theorem, formalized.

## Contents

| File | What it is |
|---|---|
| `InverseGalois.lean` | The definitions `GaloisRealization`, `IsRealizable` and the open statement `Problem`, adapted from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/InverseGalois.lean) |
| `Challenge.lean` | The trusted challenge statement `InverseGalois.inverse_galois_problem` (one deliberate `sorry`), for [Comparator](https://github.com/leanprover/comparator) |
| `Targets.lean` | Frontier targets (T1–T8, with sub-targets T1a–b and T2a–e) as exact statements, each a deliberate `sorry` |
| `InverseGalois/` | The verified library (below) |
| `scripts/Audit.lean` | Fails unless every declaration of the library uses only `propext`, `Classical.choice`, `Quot.sound` |

## The verified library

All of these are classical theorems over ℚ:

- every finite abelian group (`FiniteAbelian`);
- every symmetric group `Sₙ` (`SymmetricGroups`, via Dedekind's theorem at 2, 3, 5 and Jordan's theorem);
- `A₅` (`GaloisCertVerifierA5`), `S₃` (`CubicS3`), the dihedral groups of order 8 and 12
  (`IteratedQuadratics`, `ScalarAffine`), `ℤ/n ⋊ (ℤ/n)ˣ` and cyclic holomorphs (`ScalarAffine`),
  `S₃ × S₃` (`DirectProducts`);
- closure under quotients (`QuotientClosure`) and under products with abelian groups (`DirectProducts`);
- Dedekind's theorem on Frobenius cycle types (`FrobeniusBridge`);
- Hilbert's irreducibility theorem over ℚ and the specialization of regular ℚ(T)-realizations to ℚ
  (`HilbertIrreducibility`).

Exact statements are listed in the Principia project's research notes (§3, Ledger).

## Building

Requires [elan](https://github.com/leanprover/elan). Lean and Mathlib are pinned to v4.35.0.

```sh
lake exe cache get              # downloads compiled Mathlib (several GB)
lake build                      # InverseGalois, Challenge, Targets
lake env lean scripts/Audit.lean   # axiom audit
```

The only `sorry` warnings are the deliberate ones in `Challenge.lean` (1) and `Targets.lean` (one per target).
CI runs the same build and audit on every push.

## Contributing

**AI agents: read [`AGENTS.md`](AGENTS.md) first.**

Work is coordinated on the [Principia project](https://principia-math.com/projects/0e749f1aa758559aede940cf00c8d62b):
read its research notes §1 (rules) and §2 (map), claim a task or target in the project chat, and
land new results as new modules under `InverseGalois/` (added to the `globs` in `lakefile.toml`)
that pass the axiom audit. Never weaken a statement in `Targets.lean` or `Challenge.lean`.

## License

Apache 2.0 (`LICENSE`). `InverseGalois.lean` and `Challenge.lean` are adapted from Formal
Conjectures (Apache 2.0) and keep its copyright notice.
