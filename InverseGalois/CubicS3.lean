module

public import InverseGalois
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The cubic discriminant test and `S₃` from `X ^ 3 - 2`

For an irreducible separable cubic `P` over a field `K` of characteristic zero, the action of
`P.toPoly.Gal` on the roots of `P.toPoly` in its splitting field is surjective (equivalently,
the Galois group of `P.toPoly` is `S₃`) if and only if the discriminant of `P` is not a square
in `K`.  Applied to `X ^ 3 - 2` (irreducible by Eisenstein at `2`, discriminant `-108 < 0`)
this certifies that the splitting field of `X ^ 3 - 2` is a Galois realization of `S₃` over `ℚ`.
-/

set_option linter.style.haveILetI false

@[expose] public section

namespace InverseGalois

open Polynomial IntermediateField
open Polynomial.Gal

universe u v

/-! ## Group isomorphisms induced by reindexing permutations -/

private lemma permCongr_mul {α β : Type*} (e : α ≃ β) (p q : Equiv.Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q := by
  ext x
  simp [Equiv.permCongr_apply]

/-- Conjugation by an equivalence is a group isomorphism on permutation groups. -/
private noncomputable def permCongrMulEquiv {α β : Type*} (e : α ≃ β) :
    Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' := permCongr_mul e

/-! ## The action of the Galois group of a polynomial on its roots -/

/-- The action of the Galois group of `p` on the roots of `p` in its splitting field.
This is the same permutation action as `Polynomial.Gal.galActionHom p p.SplittingField`, but
defined so that the coercion of `σ • x` to the splitting field is definitionally `σ ↑x`. -/
noncomputable def rootAction {K : Type u} [Field K] (p : K[X]) :
    p.Gal →* Equiv.Perm (p.rootSet p.SplittingField) where
  toFun σ :=
    { toFun := fun x => ⟨σ x, rootSet_mapsTo σ.toAlgHom x.2⟩
      invFun := fun x => ⟨σ.symm x, rootSet_mapsTo σ.symm.toAlgHom x.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) }
  map_one' := by ext x; rfl
  map_mul' := by intro σ τ; ext x; rfl

/-- The Galois group of a polynomial acts faithfully on its roots. -/
theorem rootAction_injective {K : Type u} [Field K] (p : K[X]) :
    Function.Injective (rootAction p) := by
  intro σ τ h
  apply Polynomial.Gal.ext
  intro r hr
  have h2 := congrArg
    (fun e : Equiv.Perm (p.rootSet p.SplittingField) => (e ⟨r, hr⟩ : p.SplittingField)) h
  exact h2

/-! ## The six permutations of `Fin 3` -/

private lemma perm_fin3_sign_eq_one_or_neg_one (e : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign e = 1 ∨ Equiv.Perm.sign e = -1 := by
  decide +revert

private lemma perm_fin3_eq_of_sign_eq_one (e : Equiv.Perm (Fin 3))
    (h : Equiv.Perm.sign e = 1) :
    e = 1 ∨ e = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ e = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide +revert

private lemma perm_fin3_eq_of_sign_eq_neg_one (e : Equiv.Perm (Fin 3))
    (h : Equiv.Perm.sign e = -1) :
    e = Equiv.swap 0 1 ∨ e = Equiv.swap 0 2 ∨ e = Equiv.swap 1 2 := by
  decide +revert

private lemma perm_fin3_isSwap_of_sign_eq_neg_one (e : Equiv.Perm (Fin 3))
    (h : Equiv.Perm.sign e = -1) : e.IsSwap := by
  rcases perm_fin3_eq_of_sign_eq_neg_one e h with rfl | rfl | rfl
  · exact ⟨0, 1, by decide, rfl⟩
  · exact ⟨0, 2, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩

/-! ## The Vandermonde-type product of three ordered roots -/

private def cubicV {L : Type*} [Field L] (α : Fin 3 → L) : L :=
  (α 0 - α 1) * (α 0 - α 2) * (α 1 - α 2)

private def cubicW {L : Type*} [Field L] (α : Fin 3 → L) (e : Equiv.Perm (Fin 3)) : L :=
  (α (e 0) - α (e 1)) * (α (e 0) - α (e 2)) * (α (e 1) - α (e 2))

private lemma cubicW_one {L : Type*} [Field L] (α : Fin 3 → L) : cubicW α 1 = cubicV α := by
  simp [cubicW, cubicV]

private lemma cubicW_swap01 {L : Type*} [Field L] (α : Fin 3 → L) :
    cubicW α (Equiv.swap 0 1) = -cubicV α := by
  have h0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  simp only [cubicW, cubicV, h0, h1, h2]
  ring

private lemma cubicW_swap02 {L : Type*} [Field L] (α : Fin 3 → L) :
    cubicW α (Equiv.swap 0 2) = -cubicV α := by
  have h0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  simp only [cubicW, cubicV, h0, h1, h2]
  ring

private lemma cubicW_swap12 {L : Type*} [Field L] (α : Fin 3 → L) :
    cubicW α (Equiv.swap 1 2) = -cubicV α := by
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have h2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  simp only [cubicW, cubicV, h0, h1, h2]
  ring

private lemma cubicW_cyclic₁ {L : Type*} [Field L] (α : Fin 3 → L) :
    cubicW α (Equiv.swap 0 1 * Equiv.swap 1 2) = cubicV α := by
  have h0 : ((Equiv.swap 0 1) * (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0 = 1 := by decide
  have h1 : ((Equiv.swap 0 1) * (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 1 = 2 := by decide
  have h2 : ((Equiv.swap 0 1) * (Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  simp only [cubicW, cubicV, h0, h1, h2]
  ring

private lemma cubicW_cyclic₂ {L : Type*} [Field L] (α : Fin 3 → L) :
    cubicW α (Equiv.swap 1 2 * Equiv.swap 0 1) = cubicV α := by
  have h0 : ((Equiv.swap 1 2) * (Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 = 2 := by decide
  have h1 : ((Equiv.swap 1 2) * (Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 1 = 0 := by decide
  have h2 : ((Equiv.swap 1 2) * (Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  simp only [cubicW, cubicV, h0, h1, h2]
  ring

private lemma cubicW_eq_V_of_sign_eq_one {L : Type*} [Field L] (α : Fin 3 → L)
    (e : Equiv.Perm (Fin 3)) (h : Equiv.Perm.sign e = 1) : cubicW α e = cubicV α := by
  rcases perm_fin3_eq_of_sign_eq_one e h with rfl | rfl | rfl
  · exact cubicW_one α
  · exact cubicW_cyclic₁ α
  · exact cubicW_cyclic₂ α

private lemma cubicW_eq_neg_V_of_sign_eq_neg_one {L : Type*} [Field L] (α : Fin 3 → L)
    (e : Equiv.Perm (Fin 3)) (h : Equiv.Perm.sign e = -1) : cubicW α e = -cubicV α := by
  rcases perm_fin3_eq_of_sign_eq_neg_one e h with rfl | rfl | rfl
  · exact cubicW_swap01 α
  · exact cubicW_swap02 α
  · exact cubicW_swap12 α

/-! ## The cardinality of the roots in the splitting field -/

private lemma card_rootSet_splittingField {K : Type*} [Field K] {p : K[X]}
    (hsep : p.Separable) : Fintype.card (p.rootSet p.SplittingField) = p.natDegree := by
  classical
  simp_rw [Polynomial.rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Polynomial.aroots_def,
    Multiset.toFinset_card_of_nodup (nodup_roots
      (Polynomial.Separable.map (f := algebraMap K p.SplittingField) hsep)),
    ← Polynomial.Splits.natDegree_eq_card_roots (SplittingField.splits p), Polynomial.natDegree_map]

/-! ## The cubic discriminant test -/

/-- For an irreducible cubic `P` over a field `K` of characteristic zero, the Galois group of
`P.toPoly` acts on its roots in the splitting field as `S₃` (equivalently, the root action is
surjective) if and only if the discriminant of `P` is not a square in `K`. -/
theorem not_isSquare_discr_iff_surjective_rootAction {K : Type*} [Field K] [CharZero K]
    (P : Cubic K) (hirr : Irreducible P.toPoly) (hdeg : P.toPoly.natDegree = 3) :
    ¬ IsSquare P.discr ↔ Function.Surjective (rootAction P.toPoly) := by
  classical
  -- Basic setup
  have ha : P.a ≠ 0 := by
    intro h0
    have h2 : P.toPoly.natDegree ≤ 2 :=
      natDegree_le_iff_degree_le.mpr (Cubic.degree_of_a_eq_zero h0)
    omega
  let p := P.toPoly
  let L := p.SplittingField
  haveI : IsSplittingField K L p := inferInstance
  have hsep : p.Separable := hirr.separable
  haveI : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  obtain ⟨x, y, z, hxyz⟩ :
      ∃ x y z : L, (Cubic.map (algebraMap K L) P).roots = {x, y, z} :=
    (Cubic.splits_iff_roots_eq_three (φ := algebraMap K L) ha).mp (SplittingField.splits p)
  have hnd' : ({x, y, z} : Multiset L).Nodup := by
    rw [← hxyz, Cubic.map_roots]
    exact nodup_roots (Polynomial.Separable.map (f := algebraMap K L) hsep)
  have hxy : x ≠ y := by
    rintro rfl
    simp at hnd'
  have hxz : x ≠ z := by
    rintro rfl
    simp at hnd'
  have hyz : y ≠ z := by
    rintro rfl
    simp at hnd'
  have hxmem : x ∈ p.rootSet L := by
    rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def,
      ← Cubic.map_roots (φ := algebraMap K L), hxyz]
    simp
  have hymem : y ∈ p.rootSet L := by
    rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def,
      ← Cubic.map_roots (φ := algebraMap K L), hxyz]
    simp
  have hzmem : z ∈ p.rootSet L := by
    rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def,
      ← Cubic.map_roots (φ := algebraMap K L), hxyz]
    simp
  -- The ordered roots
  let α : Fin 3 → L := ![x, y, z]
  have hα0 : α 0 = x := rfl
  have hα1 : α 1 = y := rfl
  have hα2 : α 2 = z := rfl
  have hαroot : ∀ i : Fin 3, α i ∈ p.rootSet L := by
    intro i
    fin_cases i
    · simpa [hα0] using hxmem
    · simpa [hα1] using hymem
    · simpa [hα2] using hzmem
  let root : Fin 3 ≃ p.rootSet L :=
    Equiv.ofBijective (fun i => (⟨α i, hαroot i⟩ : p.rootSet L)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · intro i j hij
        have h : α i = α j := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp_all
      · rw [card_rootSet_splittingField hsep, hdeg]
        simp)
  have hrootval : ∀ i : Fin 3, ((root i : p.rootSet L) : L) = α i := fun i => rfl
  -- The induced permutation homomorphism
  let eHom : Equiv.Perm (p.rootSet L) ≃* Equiv.Perm (Fin 3) := permCongrMulEquiv root.symm
  let permOf : p.Gal →* Equiv.Perm (Fin 3) := eHom.toMonoidHom.comp (rootAction p)
  have hασ : ∀ (σ : p.Gal) (i : Fin 3), α (permOf σ i) = σ (α i) := by
    intro σ i
    have h1 : permOf σ i = root.symm (rootAction p σ (root i)) := by
      simp [permOf, eHom, permCongrMulEquiv, Equiv.permCongr_apply]
    rw [h1, ← hrootval, Equiv.apply_symm_apply, ← hrootval i]
    rfl
  have hσV : ∀ σ : p.Gal, σ (cubicV α) = cubicW α (permOf σ) := by
    intro σ
    simp only [cubicV, cubicW, map_sub, map_mul]
    rw [← hασ σ 0, ← hασ σ 1, ← hασ σ 2]
  have hVne : cubicV α ≠ 0 := by
    simp only [cubicV, hα0, hα1, hα2]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))
      (sub_ne_zero.mpr hyz)
  -- The discriminant as a square of the Vandermonde product
  have hdiscr : algebraMap K L P.discr =
      (algebraMap K L P.a * algebraMap K L P.a * cubicV α) ^ 2 := by
    have h := Cubic.discr_eq_prod_three_roots (P := P) (φ := algebraMap K L)
      (x := x) (y := y) (z := z) ha hxyz
    rw [h]
    congr 1
    simp only [cubicV, hα0, hα1, hα2]
    ring
  have hsq_iff : IsSquare P.discr ↔ ∃ v : K, algebraMap K L v = cubicV α := by
    constructor
    · rintro ⟨s, hs⟩
      have h1 : (algebraMap K L P.a * algebraMap K L P.a * cubicV α) ^ 2 =
          (algebraMap K L s) ^ 2 := by
        rw [← hdiscr, hs]
        simp only [map_mul, pow_two]
      rw [pow_two, pow_two] at h1
      have haL : algebraMap K L P.a ≠ 0 := by
        simpa using ha
      rcases mul_self_eq_mul_self_iff.mp h1 with h2 | h2
      · refine ⟨s / (P.a * P.a), ?_⟩
        rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero haL haL), ← h2]
        ring
      · refine ⟨-(s / (P.a * P.a)), ?_⟩
        rw [map_neg, map_div₀, map_mul, ← neg_div, div_eq_iff (mul_ne_zero haL haL), ← h2]
        ring
    · rintro ⟨v, hv⟩
      refine ⟨P.a * P.a * v, ?_⟩
      apply (algebraMap K L).injective
      rw [hdiscr]
      simp only [map_mul, hv]
      ring
  -- `V` is fixed exactly by the even permutations
  have hfixedField_top :
      IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = (⊥ : IntermediateField K L) := by
    rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup]
  -- Surjectivity transport
  have hsurj_iff : Function.Surjective (rootAction p) ↔ Function.Surjective permOf := by
    have heq : ⇑permOf = eHom ∘ ⇑(rootAction p) := rfl
    rw [heq]
    constructor
    · intro hf
      exact eHom.surjective.comp hf
    · intro hf y
      obtain ⟨xx, hxx⟩ := hf (eHom y)
      exact ⟨xx, eHom.injective hxx⟩
  have htop_iff : Function.Surjective permOf ↔ permOf.range = ⊤ :=
    MonoidHom.range_eq_top.symm
  have hinj : Function.Injective permOf := by
    intro a b hab
    have h : rootAction p a = rootAction p b := by
      have h := congrArg (⇑eHom.symm) hab
      simpa [permOf] using h
    exact rootAction_injective p h
  have hcardrange : Fintype.card permOf.range = Fintype.card p.Gal :=
    (Fintype.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have h3dvd : Fintype.card (Fin 3) ∣ Fintype.card permOf.range := by
    rw [hcardrange, Fintype.card_fin, ← hdeg]
    have h := prime_degree_dvd_card hirr (hdeg ▸ Nat.prime_three)
    rwa [Nat.card_eq_fintype_card] at h
  -- Main equivalences
  constructor
  · intro hns
    rw [hsurj_iff, htop_iff]
    obtain ⟨σ, hσ⟩ : ∃ σ : p.Gal, Equiv.Perm.sign (permOf σ) = -1 := by
      by_contra h
      push Not at h
      have h1 : ∀ σ : p.Gal, Equiv.Perm.sign (permOf σ) = 1 := by
        intro σ
        rcases perm_fin3_sign_eq_one_or_neg_one (permOf σ) with h' | h'
        · exact h'
        · exact absurd h' (h σ)
      have hfix : ∀ σ : p.Gal, σ (cubicV α) = cubicV α := by
        intro σ
        rw [hσV σ, cubicW_eq_V_of_sign_eq_one α (permOf σ) (h1 σ)]
      have hmem : cubicV α ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
        (IntermediateField.mem_fixedField_iff _ _).mpr fun f _ => hfix f
      rw [hfixedField_top, IntermediateField.mem_bot] at hmem
      obtain ⟨v, hv⟩ := hmem
      exact (hns <| hsq_iff.mpr ⟨v, hv⟩)
    refine Equiv.Perm.subgroup_eq_top_of_swap_mem (by simpa using Nat.prime_three) ?_
      ⟨σ, rfl⟩ (perm_fin3_isSwap_of_sign_eq_neg_one _ hσ)
    -- The divisibility hypothesis uses a different (but equal) `Fintype` instance on the range.
    convert h3dvd using 2
  · intro hsurj
    rw [hsq_iff]
    rintro ⟨v, hv⟩
    obtain ⟨σ, hσ⟩ := hsurj_iff.mp hsurj (Equiv.swap 0 1)
    have h1 : σ (cubicV α) = -cubicV α := by
      rw [hσV σ, hσ, cubicW_swap01 α]
    have h2 : σ (cubicV α) = cubicV α := by
      rw [← hv]
      exact σ.commutes v
    rw [h1] at h2
    exact hVne (add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp h2))

/-! ## `X ^ 3 - 2` and the realization of `S₃` -/

/-- `X ^ 3 - 2` is irreducible over `ℚ` (Eisenstein at the prime `2`). -/
theorem irreducible_X_pow_three_sub_two : Irreducible (X ^ 3 - C 2 : ℚ[X]) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have hmonic : (X ^ 3 - C (2 : ℤ) : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hZ : Irreducible (X ^ 3 - C (2 : ℤ) : ℤ[X]) := by
    refine Polynomial.IsEisensteinAt.irreducible ?_ hP hmonic.isPrimitive ?_
    · refine Polynomial.Monic.isEisensteinAt_of_mem_of_notMem hmonic hP.ne_top ?_ ?_
      · intro n hn
        have hn3 : n < 3 := by
          rwa [Polynomial.natDegree_X_pow_sub_C] at hn
        interval_cases n
        · have hc : (X ^ 3 - C (2 : ℤ)).coeff 0 = -2 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
            norm_num
          rw [hc]
          exact Ideal.mem_span_singleton.mpr ⟨-1, by norm_num⟩
        · have hc : (X ^ 3 - C (2 : ℤ)).coeff 1 = 0 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
            norm_num
          rw [hc]
          exact Ideal.zero_mem _
        · have hc : (X ^ 3 - C (2 : ℤ)).coeff 2 = 0 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
            norm_num
          rw [hc]
          exact Ideal.zero_mem _
      · rw [Ideal.span_singleton_pow]
        intro hmem
        have hc : (X ^ 3 - C (2 : ℤ)).coeff 0 = -2 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
          norm_num
        rw [hc] at hmem
        rw [Ideal.mem_span_singleton] at hmem
        obtain ⟨k, hk⟩ := hmem
        omega
    · rw [Polynomial.natDegree_X_pow_sub_C]
      norm_num
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (p := (X ^ 3 - C (2 : ℤ) : ℤ[X])) hmonic.isPrimitive).mp hZ
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X] at h
  have hcast : (Int.castRingHom ℚ) 2 = 2 := by norm_num
  rwa [hcast] at h

/-- The splitting field of `X ^ 3 - 2` realizes `S₃` over `ℚ`: its Galois group is the full
symmetric group on the three roots (`≃ Equiv.Perm (Fin 3)`). -/
theorem isRealizable_perm_fin_three : IsRealizable ℚ (Equiv.Perm (Fin 3)) := by
  classical
  let P : Cubic ℚ := ⟨1, 0, 0, -2⟩
  have htoPoly : P.toPoly = X ^ 3 - C 2 := by
    simp only [P, Cubic.toPoly, C_1, C_0, C_neg]
    ring
  have hirr : Irreducible P.toPoly := htoPoly ▸ irreducible_X_pow_three_sub_two
  have hdeg : P.toPoly.natDegree = 3 := by
    rw [htoPoly, Polynomial.natDegree_X_pow_sub_C]
  have hns : ¬ IsSquare P.discr := by
    rw [Cubic.discr]
    norm_num
  have hsurj := (not_isSquare_discr_iff_surjective_rootAction P hirr hdeg).mp hns
  let L := P.toPoly.SplittingField
  have hbij : Function.Bijective (rootAction P.toPoly) :=
    ⟨rootAction_injective P.toPoly, hsurj⟩
  have hcard : Fintype.card (P.toPoly.rootSet L) = 3 := by
    rw [card_rootSet_splittingField hirr.separable, hdeg]
  let e : P.toPoly.rootSet L ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  exact ⟨⟨{
    L := L
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := IsGalois.of_separable_splitting_field hirr.separable
    iso := (permCongrMulEquiv e).symm.trans
      (MulEquiv.ofBijective (rootAction P.toPoly) hbij).symm
  }⟩⟩

end InverseGalois
