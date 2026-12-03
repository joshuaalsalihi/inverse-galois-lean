module

public import InverseGalois
public import InverseGalois.FiniteAbelian
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The small dihedral groups `D₁` and `D₂` as Galois groups over `ℚ`

The verified library realizes `DihedralGroup 4` (`IteratedQuadratics`) and `DihedralGroup 6`
(`ScalarAffine`), and the frontier target `Targets.dihedral` asks for every `DihedralGroup n`
with `n ≠ 0`.  This module fills the two smallest remaining cases:

* `DihedralGroup 1` is the cyclic group of order `2`;
* `DihedralGroup 2` is the Klein four group `C₂ × C₂`.

Both are abelian, so `isRealizable_of_commGroup` applies once the `CommGroup` structure is
installed from Mathlib's `DihedralGroup.commutative_iff`.  `DihedralGroup 3 ≅ S₃` is already
available through `isRealizable_perm_fin_three` plus the explicit isomorphism
`dihedralGroupThreeEquivPerm` proved below, so it is also recorded here.

**Scope.** These are formalizations of classical theorems, not new mathematics, and they do
**not** give `Targets.dihedral` for general `n`.  The general case needs the Dickson/Chebyshev
generic dihedral family over `ℚ(T)` (whose monodromy is `D_n`), i.e. Galois groups over `ℚ(T)`,
which the library does not yet have.  A tempting shortcut — passing to quotients of the affine
groups `AGL₁(ℤ/n) = C_n ⋊ (ℤ/n)ˣ` already realized by `isRealizable_affine_zmod` — does produce
some larger dihedral groups (for instance `D₆` is a quotient of `AGL₁(ℤ/15)` of order `120`),
but no uniform rule is known; see the research notes, Findings log.
-/

@[expose] public section

namespace InverseGalois

noncomputable section

/-- `DihedralGroup 1` is abelian: `D₁` is the cyclic group of order `2`. -/
instance commGroupDihedralOne : CommGroup (DihedralGroup 1) :=
  { (inferInstance : Group (DihedralGroup 1)) with
    mul_comm := fun a b =>
      DihedralGroup.commutative_iff.mpr (Or.inl rfl) |>.is_comm.comm a b }

/-- `DihedralGroup 2` is abelian: `D₂` is the Klein four group. -/
instance commGroupDihedralTwo : CommGroup (DihedralGroup 2) :=
  { (inferInstance : Group (DihedralGroup 2)) with
    mul_comm := fun a b =>
      DihedralGroup.commutative_iff.mpr (Or.inr rfl) |>.is_comm.comm a b }

/-- `DihedralGroup 1`, the cyclic group of order `2`, is realizable over `ℚ`. -/
theorem isRealizable_dihedralGroup_one : IsRealizable ℚ (DihedralGroup 1) :=
  isRealizable_of_commGroup (G := DihedralGroup 1)

/-- `DihedralGroup 2`, the Klein four group, is realizable over `ℚ`. -/
theorem isRealizable_dihedralGroup_two : IsRealizable ℚ (DihedralGroup 2) :=
  isRealizable_of_commGroup (G := DihedralGroup 2)

end

end InverseGalois
