/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (see LICENSE).

Adapted from FormalConjectures/Wikipedia/InverseGalois.lean at revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53. This version imports Mathlib
directly and packages the open conjecture as a proposition.
-/
module

public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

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

/-- A realization of a finite group necessarily has finite degree. -/
theorem finiteDimensional_of_realization {K L G : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] [Group G] [Finite G] (e : G ≃* (L ≃ₐ[K] L)) :
    FiniteDimensional K L := by
  let : Finite (L ≃ₐ[K] L) := Finite.of_equiv G e.toEquiv
  exact IsGalois.finiteDimensional_of_finite K L

/-- The identity extension of ℚ realizes the trivial group. -/
theorem isRealizable_trivial {G : Type*} [Group G] [Subsingleton G] : IsRealizable ℚ G := by
  let : Unique G := uniqueOfSubsingleton 1
  let : Unique (ℚ ≃ₐ[ℚ] ℚ) := uniqueOfSubsingleton 1
  exact ⟨⟨{
    L := ℚ
    to_field := inferInstance
    to_algebra := Algebra.id ℚ
    to_isGalois := IsGalois.self ℚ
    iso := MulEquiv.ofUnique
  }⟩⟩

end InverseGalois
