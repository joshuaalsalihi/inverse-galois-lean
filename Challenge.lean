/-
TRUSTED CHALLENGE FILE -- the inverse Galois problem over ℚ, without proof.

Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (see LICENSE.txt in the project files).

The definitions are taken verbatim from `InverseGalois.lean` in the project files, which is adapted
from Google DeepMind's Formal Conjectures, `FormalConjectures/Wikipedia/InverseGalois.lean` at
revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (modified: imports Mathlib directly and packages
the conjecture as the proposition `Problem`). Pinned to Lean / Mathlib v4.35.0.

This file imports only Mathlib. Comparator (github.com/leanprover/comparator) checks that the
declaration of the same name in `Solution.lean` proves EXACTLY this statement, over these same
definitions, using no axioms beyond `propext`, `Quot.sound`, `Classical.choice`.

The single `sorry` below is deliberate: the problem is OPEN. There is no `Solution.lean`.
Partial results (classical cases, closure properties, Hilbert irreducibility) are in the project
files and research notes; they are not challenge targets here.
-/
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false

namespace InverseGalois

/-- A Galois extension of K together with an isomorphism from G to its Galois group. -/
structure GaloisRealization.{u, v} (K : Type u) (G : Type v) [Field K] [Group G] where
  L : Type u
  to_field : Field L
  to_algebra : Algebra K L
  to_isGalois : IsGalois K L
  iso : G ≃* (L ≃ₐ[K] L)

/-- There exists a Galois realization of G over K. -/
class IsRealizable (K G : Type*) [Field K] [Group G] where
  exists_realization : Nonempty (GaloisRealization K G)

/-- The classical inverse Galois problem over the rationals. -/
def Problem.{u} : Prop :=
  ∀ {G : Type u} [Fintype G] [Group G], IsRealizable ℚ G

/-- **The inverse Galois problem over ℚ (open).** Every finite group occurs, up to isomorphism,
as the Galois group of a finite Galois extension of `ℚ`. -/
theorem inverse_galois_problem.{u} : Problem.{u} := by
  sorry

end InverseGalois
