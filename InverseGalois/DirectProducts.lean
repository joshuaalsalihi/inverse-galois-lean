module

public import InverseGalois
public import InverseGalois.QuotientClosure
public import InverseGalois.FiniteAbelian
public import InverseGalois.CubicS3
public import InverseGalois.SymmetricGroups
public import InverseGalois.SeparableReduction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Selmer

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Invariant.Galois

/-!
# Direct-product closure of Galois realizability

This module establishes closure of `InverseGalois.IsRealizable` under direct products via
linearly disjoint composita, together with coprime-order, coprime-discriminant, and
unconditional abelian-factor product theorems over `ℚ`.

## Main definitions and results

* `InverseGalois.galSupEquivProd`: for two finite Galois intermediate fields `E₁, E₂` of `M / K`
  with trivial intersection `E₁ ⊓ E₂ = ⊥`, the Galois group of the compositum `E₁ ⊔ E₂` is
  isomorphic to `Gal(E₁/K) × Gal(E₂/K)`.
* `InverseGalois.GaloisRealization.supOfInfEqBot`: packages `E₁ ⊔ E₂` as a `GaloisRealization`
  of `G × H` from realizations inside a common extension `M / K` with `E₁ ⊓ E₂ = ⊥`.
* `InverseGalois.isRealizable_prod_of_coprime`: over any field `K`, if finite groups `G` and `H`
  have coprime orders and are realizable over `K`, then `G × H` is realizable over `K`.
* `InverseGalois.isRealizable_pi_of_pairwise_coprime`: finite indexed direct product of finite
  groups of pairwise coprime orders over any field `K`.
* `InverseGalois.isRealizable_prod_of_isCoprime_discr`: two Galois number fields over `ℚ` with
  coprime absolute discriminants yield a realization of the direct product of their Galois groups.
* `InverseGalois.not_dvd_discr_splittingField_of_separable_map` (re-exported from
  `InverseGalois.SeparableReduction`): if `f : ℤ[X]` is monic and
  separable over `ℚ`, and `f mod p` is separable over `ZMod p`, then `p` does not divide the
  discriminant of the splitting field of `f`.
* `InverseGalois.exists_surjective_units_zmod_coprime_of_commGroup`: every finite abelian group
  is a quotient of `(ZMod m)ˣ` for some positive squarefree `m` whose prime factors all exceed
  any prescribed bound `B`.
* `InverseGalois.isCoprime_discr_cyclotomic`: a number field whose discriminant is coprime to `m`
  has discriminant coprime to that of `ℚ(ζ_m)`.
* `InverseGalois.isRealizable_prod_of_commGroup`: over `ℚ`, if a finite group `G` is realizable,
  then `G × A` is realizable for EVERY finite abelian group `A` (no coprimality needed).
* `InverseGalois.isRealizable_symmetric_prod_commGroup`: `(S ≃ S) × A` is realizable over `ℚ`
  for every finite type `S` and finite abelian group `A`.
* `InverseGalois.isRealizable_perm_fin_three_prod_self`: `S₃ × S₃` is realizable over `ℚ` via
  the coprime-discriminant splitting fields of `X ^ 3 - 2` and `X ^ 3 - X - 1`.
-/

set_option linter.style.haveILetI false

@[expose] public section

namespace InverseGalois

open Polynomial IntermediateField
open scoped NumberField

universe u v w

/-! ## Compositum of disjoint Galois intermediate fields -/

/-- The Galois group of the compositum `E₁ ⊔ E₂` of two finite Galois intermediate fields with
trivial intersection `E₁ ⊓ E₂ = ⊥` is isomorphic to `Gal(E₁/K) × Gal(E₂/K)`. -/
noncomputable def galSupEquivProd {K M : Type*} [Field K] [Field M] [Algebra K M]
    (E₁ E₂ : IntermediateField K M) [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    [IsGalois K E₁] [IsGalois K E₂] (hinf : E₁ ⊓ E₂ = ⊥) :
    Gal(↑(E₁ ⊔ E₂)/K) ≃* Gal(E₁/K) × Gal(E₂/K) := by
  haveI : FiniteDimensional K ↥(E₁ ⊔ E₂) := IntermediateField.finiteDimensional_sup E₁ E₂
  haveI : Normal K ↥(E₁ ⊔ E₂) := inferInstance
  haveI : Algebra.IsSeparable K ↥(E₁ ⊔ E₂) := inferInstance
  haveI : IsGalois K ↥(E₁ ⊔ E₂) := {}
  have hld : E₁.LinearDisjoint E₂ := IntermediateField.LinearDisjoint.of_inf_eq_bot hinf
  have hinj : Function.Injective (IntermediateField.restrictNormalHomSupProd E₁ E₂) :=
    IntermediateField.restrictNormalHomSupProd_injective E₁ E₂
  have hcard : Nat.card Gal(↑(E₁ ⊔ E₂)/K) = Nat.card (Gal(E₁/K) × Gal(E₂/K)) := by
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank, hld.finrank_sup]
  have hbij : Function.Bijective (IntermediateField.restrictNormalHomSupProd E₁ E₂) :=
    (Nat.bijective_iff_injective_and_card (IntermediateField.restrictNormalHomSupProd E₁ E₂)).mpr
      ⟨hinj, hcard⟩
  exact MulEquiv.ofBijective (IntermediateField.restrictNormalHomSupProd E₁ E₂) hbij

/-- Package the compositum `E₁ ⊔ E₂` of two disjoint finite Galois intermediate fields inside
`M / K` as a `GaloisRealization K (G × H)`. -/
noncomputable def GaloisRealization.supOfInfEqBot {K M : Type u} {G : Type v} {H : Type w}
    [Field K] [Field M] [Algebra K M] [Group G] [Group H]
    (E₁ E₂ : IntermediateField K M) [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    [IsGalois K E₁] [IsGalois K E₂] (hinf : E₁ ⊓ E₂ = ⊥)
    (e₁ : G ≃* Gal(E₁/K)) (e₂ : H ≃* Gal(E₂/K)) :
    GaloisRealization K (G × H) := by
  haveI : FiniteDimensional K ↥(E₁ ⊔ E₂) := IntermediateField.finiteDimensional_sup E₁ E₂
  haveI : Normal K ↥(E₁ ⊔ E₂) := inferInstance
  haveI : Algebra.IsSeparable K ↥(E₁ ⊔ E₂) := inferInstance
  haveI : IsGalois K ↥(E₁ ⊔ E₂) := {}
  exact
    { L := ↥(E₁ ⊔ E₂)
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := inferInstance
      iso := (e₁.prodCongr e₂).trans (galSupEquivProd E₁ E₂ hinf).symm }

/-! ## Coprime-order direct products over any field -/

/-- If two finite groups `G` and `H` have coprime orders and are realizable over a field `K`,
then their direct product `G × H` is realizable over `K`. -/
theorem isRealizable_prod_of_coprime {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (hG : IsRealizable K G) (hH : IsRealizable K H) :
    IsRealizable K (G × H) := by
  obtain ⟨rG⟩ := hG.exists_realization
  obtain ⟨rH⟩ := hH.exists_realization
  letI := rG.to_field
  letI := rG.to_algebra
  letI := rG.to_isGalois
  letI := rH.to_field
  letI := rH.to_algebra
  letI := rH.to_isGalois
  haveI : FiniteDimensional K rG.L := finiteDimensional_of_realization rG.iso
  haveI : FiniteDimensional K rH.L := finiteDimensional_of_realization rH.iso
  let f₁ : rG.L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let f₂ : rH.L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E₁ : IntermediateField K (AlgebraicClosure K) := f₁.fieldRange
  let E₂ : IntermediateField K (AlgebraicClosure K) := f₂.fieldRange
  let eq₁ : rG.L ≃ₐ[K] E₁ := AlgEquiv.ofInjectiveField f₁
  let eq₂ : rH.L ≃ₐ[K] E₂ := AlgEquiv.ofInjectiveField f₂
  haveI : FiniteDimensional K E₁ := eq₁.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional K E₂ := eq₂.toLinearEquiv.finiteDimensional
  haveI : IsGalois K E₁ := IsGalois.of_algEquiv eq₁
  haveI : IsGalois K E₂ := IsGalois.of_algEquiv eq₂
  have hfin₁ : Module.finrank K E₁ = Nat.card G := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr (rG.iso.trans (AlgEquiv.autCongr eq₁)).toEquiv).symm
  have hfin₂ : Module.finrank K E₂ = Nat.card H := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr (rH.iso.trans (AlgEquiv.autCongr eq₂)).toEquiv).symm
  have hinf : E₁ ⊓ E₂ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    letI : Algebra ↥(E₁ ⊓ E₂) E₁ := (IntermediateField.inclusion inf_le_left).toAlgebra
    letI : Algebra ↥(E₁ ⊓ E₂) E₂ := (IntermediateField.inclusion inf_le_right).toAlgebra
    haveI : IsScalarTower K ↥(E₁ ⊓ E₂) E₁ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower K ↥(E₁ ⊓ E₂) E₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hdvd₁ : Module.finrank K ↥(E₁ ⊓ E₂) ∣ Nat.card G := by
      rw [← hfin₁]
      exact ⟨Module.finrank ↥(E₁ ⊓ E₂) E₁, (Module.finrank_mul_finrank K ↥(E₁ ⊓ E₂) E₁).symm⟩
    have hdvd₂ : Module.finrank K ↥(E₁ ⊓ E₂) ∣ Nat.card H := by
      rw [← hfin₂]
      exact ⟨Module.finrank ↥(E₁ ⊓ E₂) E₂, (Module.finrank_mul_finrank K ↥(E₁ ⊓ E₂) E₂).symm⟩
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd₁ hdvd₂)
  exact ⟨⟨GaloisRealization.supOfInfEqBot E₁ E₂ hinf
    (rG.iso.trans (AlgEquiv.autCongr eq₁))
    (rH.iso.trans (AlgEquiv.autCongr eq₂))⟩⟩

private theorem isRealizable_fin_pi_of_pairwise_coprime {K : Type u} [Field K] :
    ∀ (k : ℕ) (G : Fin k → Type v) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      Pairwise (fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) →
      (∀ i, IsRealizable K (G i)) →
      IsRealizable K (∀ i, G i)
  | 0, G, _, _, _, _ => by
      haveI : Unique (∀ i : Fin 0, G i) := inferInstance
      haveI : Unique (K ≃ₐ[K] K) := uniqueOfSubsingleton 1
      exact ⟨⟨{
        L := K
        to_field := inferInstance
        to_algebra := Algebra.id K
        to_isGalois := IsGalois.self K
        iso := MulEquiv.ofUnique
      }⟩⟩
  | k + 1, G, _, _, hcop, hG => by
      let G' : Fin k → Type v := fun i => G i.castSucc
      have hcop' : Pairwise (fun i j => Nat.Coprime (Nat.card (G' i)) (Nat.card (G' j))) :=
        fun _ _ hij => hcop ((Fin.castSucc_injective k).ne hij)
      have hIH : IsRealizable K (∀ i : Fin k, G' i) :=
        isRealizable_fin_pi_of_pairwise_coprime k G' hcop' (fun i => hG i.castSucc)
      have hcopLast : Nat.Coprime (Nat.card (∀ i : Fin k, G' i)) (Nat.card (G (Fin.last k))) := by
        rw [Nat.card_pi]
        exact Nat.Coprime.prod_left fun i _ => hcop (Fin.castSucc_ne_last i)
      have hprod : IsRealizable K ((∀ i : Fin k, G' i) × G (Fin.last k)) :=
        isRealizable_prod_of_coprime hcopLast hIH (hG (Fin.last k))
      let e : ((∀ i : Fin k, G' i) × G (Fin.last k)) ≃* (∀ i : Fin (k + 1), G i) :=
        { toFun := fun p i => Fin.lastCases p.2 (fun j => p.1 j) i
          invFun := fun f => (fun j => f j.castSucc, f (Fin.last k))
          left_inv := fun p => Prod.ext (funext fun j => by simp) (by simp)
          right_inv := fun f => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          map_mul' := fun p q => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
      exact isRealizable_of_mulEquiv e hprod

/-- Any finite direct product of finite groups of pairwise coprime orders, each realizable over
a field `K`, is realizable over `K`. -/
theorem isRealizable_pi_of_pairwise_coprime {K : Type u} {ι : Type w} [Field K] [Finite ι]
    {G : ι → Type v} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (hG : ∀ i, IsRealizable K (G i)) :
    IsRealizable K (∀ i, G i) := by
  haveI := Fintype.ofFinite ι
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcop' : Pairwise fun i j : Fin (Fintype.card ι) =>
      Nat.Coprime (Nat.card (G (σ.symm i))) (Nat.card (G (σ.symm j))) :=
    fun _ _ hij => hcop (σ.symm.injective.ne hij)
  have hfin := isRealizable_fin_pi_of_pairwise_coprime (K := K) (Fintype.card ι)
    (fun j => G (σ.symm j)) hcop' (fun j => hG (σ.symm j))
  let e : (∀ j : Fin (Fintype.card ι), G (σ.symm j)) ≃* (∀ i : ι, G i) :=
    ({ Equiv.piCongrLeft' G σ with map_mul' := fun _ _ => rfl } :
      (∀ i : ι, G i) ≃* (∀ j : Fin (Fintype.card ι), G (σ.symm j))).symm
  exact isRealizable_of_mulEquiv e hfin

/-! ## Coprime-discriminant direct products over `ℚ` -/

/-- Two finite Galois number fields `L₁`, `L₂` over `ℚ` with coprime absolute discriminants
realize `Gal(L₁/ℚ) × Gal(L₂/ℚ)` over `ℚ` via their compositum. -/
theorem isRealizable_prod_of_isCoprime_discr {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    [NumberField L₁] [NumberField L₂] [IsGalois ℚ L₁] [IsGalois ℚ L₂]
    (hcop : IsCoprime (NumberField.discr L₁) (NumberField.discr L₂)) :
    IsRealizable ℚ (Gal(L₁/ℚ) × Gal(L₂/ℚ)) := by
  let f₁ : L₁ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let f₂ : L₂ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let E₁ : IntermediateField ℚ (AlgebraicClosure ℚ) := f₁.fieldRange
  let E₂ : IntermediateField ℚ (AlgebraicClosure ℚ) := f₂.fieldRange
  let eq₁ : L₁ ≃ₐ[ℚ] E₁ := AlgEquiv.ofInjectiveField f₁
  let eq₂ : L₂ ≃ₐ[ℚ] E₂ := AlgEquiv.ofInjectiveField f₂
  haveI : FiniteDimensional ℚ E₁ := eq₁.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ E₂ := eq₂.toLinearEquiv.finiteDimensional
  haveI : IsGalois ℚ E₁ := IsGalois.of_algEquiv eq₁
  haveI : IsGalois ℚ E₂ := IsGalois.of_algEquiv eq₂
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := E₁ ⊔ E₂
  haveI : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup E₁ E₂
  haveI : NumberField M := {}
  let E₁' : IntermediateField ℚ M := E₁.restrict le_sup_left
  let E₂' : IntermediateField ℚ M := E₂.restrict le_sup_right
  let r₁ : E₁ ≃ₐ[ℚ] E₁' := IntermediateField.restrictAlgEquiv le_sup_left
  let r₂ : E₂ ≃ₐ[ℚ] E₂' := IntermediateField.restrictAlgEquiv le_sup_right
  haveI : FiniteDimensional ℚ E₁' := r₁.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ E₂' := r₂.toLinearEquiv.finiteDimensional
  haveI : NumberField E₁' := {}
  haveI : NumberField E₂' := {}
  haveI : IsGalois ℚ E₁' := IsGalois.of_algEquiv r₁
  haveI : IsGalois ℚ E₂' := IsGalois.of_algEquiv r₂
  have hd₁ : NumberField.discr E₁' = NumberField.discr L₁ :=
    NumberField.discr_eq_discr_of_algEquiv E₁' (r₁.symm.trans eq₁.symm)
  have hd₂ : NumberField.discr E₂' = NumberField.discr L₂ :=
    NumberField.discr_eq_discr_of_algEquiv E₂' (r₂.symm.trans eq₂.symm)
  have hld : E₁'.LinearDisjoint E₂' :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L := M) E₁' E₂' (by rw [hd₁, hd₂]; exact hcop)
  have hinf' : E₁' ⊓ E₂' = ⊥ := hld.inf_eq_bot
  exact ⟨⟨GaloisRealization.supOfInfEqBot E₁' E₂' hinf'
    (AlgEquiv.autCongr (eq₁.trans r₁))
    (AlgEquiv.autCongr (eq₂.trans r₂))⟩⟩

/-- Transport `isRealizable_prod_of_isCoprime_discr` along group isomorphisms `G ≃* Gal(L₁/ℚ)`
and `H ≃* Gal(L₂/ℚ)`. -/
theorem isRealizable_prod_of_galois_isCoprime_discr {L₁ L₂ : Type*} {G : Type v} {H : Type w}
    [Field L₁] [Field L₂] [NumberField L₁] [NumberField L₂] [IsGalois ℚ L₁] [IsGalois ℚ L₂]
    [Group G] [Group H]
    (e₁ : G ≃* Gal(L₁/ℚ)) (e₂ : H ≃* Gal(L₂/ℚ))
    (hcop : IsCoprime (NumberField.discr L₁) (NumberField.discr L₂)) :
    IsRealizable ℚ (G × H) :=
  isRealizable_of_mulEquiv (e₁.symm.prodCongr e₂.symm)
    (isRealizable_prod_of_isCoprime_discr hcop)

/-! ## Cyclotomic discriminant avoidance and abelian-factor direct products over `ℚ` -/

private theorem exists_strictMono_prime_gt_modEq_one (B : ℕ) :
    ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, n i ≠ 0) →
      ∃ p : Fin k → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧
        (∀ i, B < p i) ∧ (∀ i, p i ≡ 1 [MOD n i])
  | 0, _, _ =>
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, n, hn => by
      obtain ⟨p', hp'_mono, hp'_prime, hp'_gt, hp'_mod⟩ :=
        exists_strictMono_prime_gt_modEq_one B k (fun i => n i.castSucc) (fun i => hn i.castSucc)
      let M : ℕ := max B (Finset.univ.sup p')
      obtain ⟨q, hq_prime, hMq, hq_mod⟩ := Nat.exists_prime_gt_modEq_one M (hn (Fin.last k))
      refine ⟨Fin.snoc p' q, ?_, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt
              (le_trans (Finset.le_sup (f := p') (Finset.mem_univ i')) (le_max_right B _)) hMq
          · exact absurd hij (lt_irrefl _)
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
          · simp only [Fin.snoc_castSucc]
            exact hp'_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
          · exact absurd hij (not_lt_of_ge (Fin.le_last _))
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [Fin.snoc_last] using hq_prime
        · simpa [Fin.snoc_castSucc] using hp'_prime i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.snoc_last]
          exact lt_of_le_of_lt (le_max_left B _) hMq
        · simpa [Fin.snoc_castSucc] using hp'_gt i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [Fin.snoc_last] using hq_mod
        · simpa [Fin.snoc_castSucc] using hp'_mod i'

private def zmodProdRingEquivPi' :
    ∀ (k : ℕ) (a : Fin k → ℕ), Pairwise (fun i j => (a i).Coprime (a j)) →
      ZMod (∏ i, a i) ≃+* ∀ i, ZMod (a i)
  | 0, a, _ =>
      (ZMod.ringEquivCongr (Fin.prod_univ_zero a)).trans
        { toFun := fun _ i => i.elim0
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => funext fun i => i.elim0
          map_mul' := fun _ _ => funext fun i => i.elim0
          map_add' := fun _ _ => funext fun i => i.elim0 }
  | k + 1, a, ha =>
      let a' : Fin k → ℕ := fun i => a i.castSucc
      have ha' : Pairwise (fun i j => (a' i).Coprime (a' j)) :=
        fun _ _ hij => ha ((Fin.castSucc_injective k).ne hij)
      have hcop : (∏ i : Fin k, a' i).Coprime (a (Fin.last k)) :=
        Nat.Coprime.prod_left fun i _ => ha (Fin.castSucc_ne_last i)
      let e0 : ZMod (∏ i : Fin (k + 1), a i) ≃+* ZMod ((∏ i : Fin k, a' i) * a (Fin.last k)) :=
        ZMod.ringEquivCongr (Fin.prod_univ_castSucc a)
      let e1 : ZMod ((∏ i : Fin k, a' i) * a (Fin.last k)) ≃+*
          ZMod (∏ i : Fin k, a' i) × ZMod (a (Fin.last k)) :=
        ZMod.chineseRemainder hcop
      let e2 : ZMod (∏ i : Fin k, a' i) × ZMod (a (Fin.last k)) ≃+*
          (∀ i : Fin k, ZMod (a' i)) × ZMod (a (Fin.last k)) :=
        RingEquiv.prodCongr (zmodProdRingEquivPi' k a' ha') (RingEquiv.refl _)
      let e3 : (∀ i : Fin k, ZMod (a' i)) × ZMod (a (Fin.last k)) ≃+*
          ∀ i : Fin (k + 1), ZMod (a i) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          left_inv := fun p =>
            Prod.ext (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
          right_inv := fun f => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · exact Fin.snoc_last _ _
            · exact Fin.snoc_castSucc _ _ j
          map_mul' := fun p q => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          map_add' := fun p q => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc] }
      ((e0.trans e1).trans e2).trans e3

private theorem exists_surjective_units_zmod_prime_to_mult {p d : ℕ}
    (hp : p.Prime) (hd : d ≠ 0) (hmod : p ≡ 1 [MOD d]) :
    ∃ f : (ZMod p)ˣ →* Multiplicative (ZMod d), Function.Surjective f := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨hd⟩
  have hdiv : d ∣ Nat.card (ZMod p)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
    exact (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
  let e : (ZMod p)ˣ ≃* Multiplicative (ZMod (Nat.card (ZMod p)ˣ)) :=
    (zmodCyclicMulEquiv (inferInstance : IsCyclic (ZMod p)ˣ)).symm
  let q : Multiplicative (ZMod (Nat.card (ZMod p)ˣ)) →* Multiplicative (ZMod d) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hdiv (ZMod d)).toAddMonoidHom
  refine ⟨q.comp e.toMonoidHom, ?_⟩
  have hq : Function.Surjective q := fun x =>
    ⟨Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod (Nat.card (ZMod p)ˣ)), by
      change Multiplicative.ofAdd
        (ZMod.castHom hdiv (ZMod d) ((Multiplicative.toAdd x).val : ZMod (Nat.card (ZMod p)ˣ))) = x
      simp only [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
  exact hq.comp e.surjective

/-- Every finite abelian group `A` (in any universe) is a quotient of `(ZMod m)ˣ` for some
positive squarefree integer `m` whose prime divisors all exceed any prescribed bound `B`. -/
theorem exists_surjective_units_zmod_coprime_of_commGroup {A : Type u} [CommGroup A] [Finite A]
    (B : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ (∀ p, p.Prime → p ∣ m → B < p) ∧
      ∃ f : (ZMod m)ˣ →* A, Function.Surjective f := by
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reindex : (∀ i : ι, Multiplicative (ZMod (n i))) ≃*
      (∀ j : Fin (Fintype.card ι), Multiplicative (ZMod (n (σ.symm j)))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (n i))) σ with
      map_mul' := fun _ _ => rfl }
  have hn' : ∀ j : Fin (Fintype.card ι), n (σ.symm j) ≠ 0 :=
    fun j => Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn (σ.symm j)))
  obtain ⟨p, hp_mono, hp_prime, hp_gt, hp_mod⟩ :=
    exists_strictMono_prime_gt_modEq_one B (Fintype.card ι) (fun j => n (σ.symm j)) hn'
  have hcop : Pairwise fun i j => (p i).Coprime (p j) :=
    fun i j hij => (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr (hp_mono.injective.ne hij)
  let m : ℕ := ∏ i : Fin (Fintype.card ι), p i
  have hm : 0 < m := Finset.prod_pos fun i _ => (hp_prime i).pos
  have hm_sq : Squarefree m :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun i _ j _ hij => Nat.coprime_iff_isRelPrime.mp (hcop hij))
      (fun i _ => (hp_prime i).squarefree)
  have hm_gt : ∀ q, q.Prime → q ∣ m → B < q := by
    intro q hq hqm
    obtain ⟨i, -, hqi⟩ := hq.prime.exists_mem_finset_dvd hqm
    have heq : q = p i := (Nat.prime_dvd_prime_iff_eq hq (hp_prime i)).mp hqi
    rw [heq]
    exact hp_gt i
  have hsurj : ∀ i : Fin (Fintype.card ι),
      ∃ g : (ZMod (p i))ˣ →* Multiplicative (ZMod (n (σ.symm i))), Function.Surjective g :=
    fun i => exists_surjective_units_zmod_prime_to_mult (hp_prime i) (hn' i) (hp_mod i)
  choose g hg using hsurj
  let π : (∀ i : Fin (Fintype.card ι), (ZMod (p i))ˣ) →*
      (∀ i : Fin (Fintype.card ι), Multiplicative (ZMod (n (σ.symm i)))) :=
    { toFun := fun x i => g i (x i)
      map_one' := funext fun i => map_one (g i)
      map_mul' := fun x y => funext fun i => map_mul (g i) (x i) (y i) }
  have hπ : Function.Surjective π :=
    fun y => ⟨fun i => (hg i (y i)).choose, funext fun i => (hg i (y i)).choose_spec⟩
  let eU : (ZMod m)ˣ ≃* ∀ i : Fin (Fintype.card ι), (ZMod (p i))ˣ :=
    (Units.mapEquiv (zmodProdRingEquivPi' (Fintype.card ι) p hcop).toMulEquiv).trans MulEquiv.piUnits
  let e' : (∀ j : Fin (Fintype.card ι), Multiplicative (ZMod (n (σ.symm j)))) ≃* A :=
    reindex.symm.trans e.symm
  exact ⟨m, hm, hm_sq, hm_gt, e'.toMonoidHom.comp (π.comp eU.toMonoidHom),
    e'.surjective.comp (hπ.comp eU.surjective)⟩

/-- If `m > 0` is coprime to `|discr L|` for a number field `L`, then `discr L` is coprime to
the absolute discriminant of any `m`-th cyclotomic extension `K / ℚ`. -/
theorem isCoprime_discr_cyclotomic {L K : Type*} [Field L] [NumberField L]
    [Field K] [CharZero K] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (hcop : Nat.Coprime m (NumberField.discr L).natAbs) :
    haveI : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
    IsCoprime (NumberField.discr L) (NumberField.discr K) := by
  haveI : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
  rw [Int.isCoprime_iff_nat_coprime, IsCyclotomicExtension.Rat.natAbs_discr m K]
  exact ((hcop.pow_left m.totient).coprime_div_left
    (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos m))).symm

/-- If a finite group `G` is realizable over `ℚ`, then `G × A` is realizable over `ℚ` for every
finite abelian group `A` (with no coprimality assumption on `|G|` and `|A|`). -/
theorem isRealizable_prod_of_commGroup {G : Type u} {A : Type v}
    [Group G] [Finite G] [CommGroup A] [Finite A] (hG : IsRealizable ℚ G) :
    IsRealizable ℚ (G × A) := by
  obtain ⟨⟨L, hF, hA, hGal, iso⟩⟩ := hG.exists_realization
  letI : Field L := hF
  haveI : CharZero L := by
    letI : Algebra ℚ L := hA
    exact charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hAeq : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst hAeq
  letI : IsGalois ℚ L := hGal
  haveI : FiniteDimensional ℚ L := finiteDimensional_of_realization iso
  haveI : NumberField L := NumberField.mk
  let D : ℕ := (NumberField.discr L).natAbs
  obtain ⟨m, hm_pos, -, hm_gt, f, hf⟩ :=
    exists_surjective_units_zmod_coprime_of_commGroup (A := A) D
  haveI : NeZero m := ⟨hm_pos.ne'⟩
  have hcop_mD : Nat.Coprime m D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hqm : q ∣ m := dvd_trans hqdvd (Nat.gcd_dvd_left m D)
    have hqD : q ∣ D := dvd_trans hqdvd (Nat.gcd_dvd_right m D)
    have hDpos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
    have hqle : q ≤ D := Nat.le_of_dvd hDpos hqD
    exact not_lt_of_ge hqle (hm_gt q hq hqm)
  haveI hcyc : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := by
    have hsub : CyclotomicField.algebra m ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have hraw := CyclotomicField.isCyclotomicExtension m ℚ
    rw [hsub] at hraw
    exact hraw
  haveI : NumberField (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.numberField {m} ℚ (CyclotomicField m ℚ)
  haveI : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  have hcop_discr : IsCoprime (NumberField.discr L) (NumberField.discr (CyclotomicField m ℚ)) :=
    isCoprime_discr_cyclotomic m hcop_mD
  let eCyc : (ZMod m)ˣ ≃* Gal(CyclotomicField m ℚ/ℚ) :=
    (IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ)
      (Polynomial.cyclotomic.irreducible_rat hm_pos)).symm
  have hprod : IsRealizable ℚ (G × (ZMod m)ˣ) :=
    isRealizable_prod_of_galois_isCoprime_discr iso eCyc hcop_discr
  let π : G × (ZMod m)ˣ →* G × A :=
    { toFun := fun p => (p.1, f p.2)
      map_one' := Prod.ext rfl (map_one f)
      map_mul' := fun p q => Prod.ext rfl (map_mul f p.2 q.2) }
  have hπ : Function.Surjective π := fun ⟨g, a⟩ => by
    obtain ⟨u, rfl⟩ := hf a
    exact ⟨(g, u), rfl⟩
  exact isRealizable_of_surjective π hπ hprod

/-- Symmetric form of `isRealizable_prod_of_commGroup`: `A × G` is realizable over `ℚ` whenever
`G` is a finite realizable group and `A` is a finite abelian group. -/
theorem isRealizable_commGroup_prod {A : Type u} {G : Type v}
    [CommGroup A] [Finite A] [Group G] [Finite G] (hG : IsRealizable ℚ G) :
    IsRealizable ℚ (A × G) :=
  isRealizable_of_mulEquiv (MulEquiv.prodComm (M := G) (N := A))
    (isRealizable_prod_of_commGroup hG)

/-- Variant of `isRealizable_prod_of_commGroup` for groups carrying `[Group A] [IsMulCommutative A]`. -/
theorem isRealizable_prod_of_isMulCommutative {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] [IsMulCommutative A] [Finite A] (hG : IsRealizable ℚ G) :
    IsRealizable ℚ (G × A) := by
  let : CommGroup A := { ‹Group A› with mul_comm := mul_comm' }
  exact isRealizable_prod_of_commGroup hG

/-- Variant of `isRealizable_prod_of_commGroup` for finite cyclic groups `A`. -/
theorem isRealizable_prod_of_isCyclic {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] [IsCyclic A] [Finite A] (hG : IsRealizable ℚ G) :
    IsRealizable ℚ (G × A) :=
  isRealizable_prod_of_isMulCommutative hG

/-! ## Corollaries -/

/-- Every direct product `(S ≃ S) × A` of a finite symmetric group and a finite abelian group
is realizable as a Galois group over `ℚ`. -/
theorem isRealizable_symmetric_prod_commGroup {S : Type u} {A : Type v}
    [Fintype S] [CommGroup A] [Finite A] :
    IsRealizable ℚ ((S ≃ S) × A) :=
  isRealizable_prod_of_commGroup isRealizable_symmetric

private theorem isCoprime_discr_x3_sub_2_and_x3_sub_x_sub_1 :
    let f₁ : ℤ[X] := X ^ 3 - C 2
    let f₂ : ℤ[X] := X ^ 3 - X - 1
    let L₁ := (f₁.map (Int.castRingHom ℚ)).SplittingField
    let L₂ := (f₂.map (Int.castRingHom ℚ)).SplittingField
    haveI : NumberField L₁ := {}
    haveI : NumberField L₂ := {}
    IsCoprime (NumberField.discr L₁) (NumberField.discr L₂) := by
  let f₁ : ℤ[X] := X ^ 3 - C 2
  let f₂ : ℤ[X] := X ^ 3 - X - 1
  let L₁ := (f₁.map (Int.castRingHom ℚ)).SplittingField
  let L₂ := (f₂.map (Int.castRingHom ℚ)).SplittingField
  haveI : NumberField L₁ := {}
  haveI : NumberField L₂ := {}
  have hf₁_monic : f₁.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hf₂_monic : f₂.Monic := by
    dsimp only [f₂]
    rw [sub_sub]
    apply Polynomial.monic_X_pow_sub
    calc (X + 1 : ℤ[X]).degree ≤ 1 := by compute_degree
      _ < 3 := by norm_num
  have hf₁_mapQ : f₁.map (Int.castRingHom ℚ) = X ^ 3 - C 2 := by
    dsimp only [f₁]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have h2 : (Int.castRingHom ℚ) 2 = 2 := by norm_num
    rw [h2]
  have hf₂_mapQ : f₂.map (Int.castRingHom ℚ) = X ^ 3 - X - 1 := by
    dsimp only [f₂]
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
  have hsep₁ : (f₁.map (Int.castRingHom ℚ)).Separable := by
    rw [hf₁_mapQ]
    exact irreducible_X_pow_three_sub_two.separable
  have hsep₂ : (f₂.map (Int.castRingHom ℚ)).Separable := by
    rw [hf₂_mapQ]
    exact (Polynomial.X_pow_sub_X_sub_one_irreducible_rat (n := 3) (by norm_num)).separable
  -- Show no prime divides both `discr L₁` and `discr L₂`.
  dsimp only
  rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp₁ : (p : ℤ) ∣ NumberField.discr L₁ :=
    Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
  have hp₂ : (p : ℤ) ∣ NumberField.discr L₂ :=
    Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
  haveI : Fact p.Prime := ⟨hp⟩
  -- First, `p` must be `2` or `3` (since `f₁ mod p` is separable for `p ∉ {2, 3}`).
  have hp23 : p = 2 ∨ p = 3 := by
    by_contra hnot
    push Not at hnot
    have h6ne : (6 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd6 : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h0
      have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
      have h2le : 2 ≤ p := hp.two_le
      interval_cases p
      · exact hnot.1 rfl
      · exact hnot.2 rfl
      · exact absurd hp (by decide)
      · exact absurd hdvd6 (by decide)
      · exact absurd hp (by decide)
    have hsepP₁ : (f₁.map (Int.castRingHom (ZMod p))).Separable := by
      rw [Polynomial.separable_def]
      refine ⟨C (-(3 : ZMod p) * (6 : ZMod p)⁻¹), C (6 : ZMod p)⁻¹ * X, ?_⟩
      have hmap : f₁.map (Int.castRingHom (ZMod p)) = X ^ 3 - C (2 : ZMod p) := by
        dsimp only [f₁]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
      have hderiv : Polynomial.derivative (X ^ 3 - C (2 : ZMod p)) = C (3 : ZMod p) * X ^ 2 := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          sub_zero]
        norm_num
      rw [hmap, hderiv]
      have h6inv : (6 : ZMod p) * (6 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h6ne
      have hcalc : C (-(3 : ZMod p) * (6 : ZMod p)⁻¹) * (X ^ 3 - C (2 : ZMod p)) +
          C (6 : ZMod p)⁻¹ * X * (C (3 : ZMod p) * X ^ 2) =
          C ((6 : ZMod p) * (6 : ZMod p)⁻¹) := by
        have hC6 : C (6 : ZMod p) = C (3 : ZMod p) * C (2 : ZMod p) := by
          rw [← map_mul]; norm_num
        simp only [map_mul, map_neg]
        rw [hC6]
        ring
      rw [hcalc, h6inv, map_one]
    exact not_dvd_discr_splittingField_of_separable_map f₁ hf₁_monic hsep₁ hp hsepP₁ hp₁
  -- Second, for `p ∈ {2, 3}`, `23 ≠ 0` in `ZMod p`, so `f₂ mod p` is separable!
  have h23ne : (23 : ZMod p) ≠ 0 := by
    rcases hp23 with rfl | rfl
    · intro h; exact absurd ((ZMod.natCast_eq_zero_iff 23 2).mp h) (by decide)
    · intro h; exact absurd ((ZMod.natCast_eq_zero_iff 23 3).mp h) (by decide)
  have hsepP₂ : (f₂.map (Int.castRingHom (ZMod p))).Separable := by
    rw [Polynomial.separable_def]
    let inv23 : ZMod p := (23 : ZMod p)⁻¹
    refine ⟨C (-inv23) * (C (-18 : ZMod p) * X + C (27 : ZMod p)),
      C (-inv23) * (C (6 : ZMod p) * X ^ 2 - C (9 : ZMod p) * X - C (4 : ZMod p)), ?_⟩
    have hmap : f₂.map (Int.castRingHom (ZMod p)) = X ^ 3 - X - 1 := by
      dsimp only [f₂]
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one]
    have hderiv : Polynomial.derivative (X ^ 3 - X - 1 : (ZMod p)[X]) =
        C (3 : ZMod p) * X ^ 2 - 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]
      norm_num
    rw [hmap, hderiv]
    have h23inv : (23 : ZMod p) * inv23 = 1 := mul_inv_cancel₀ h23ne
    have hbez : (C (-18 : ZMod p) * X + C (27 : ZMod p)) * (X ^ 3 - X - 1) +
        (C (6 : ZMod p) * X ^ 2 - C (9 : ZMod p) * X - C (4 : ZMod p)) *
          (C (3 : ZMod p) * X ^ 2 - 1) = C (-23 : ZMod p) := by
      have h18 : (C (-18 : ZMod p) : (ZMod p)[X]) = - (18 : (ZMod p)[X]) := by
        rw [map_neg, map_ofNat]
      have h27 : (C (27 : ZMod p) : (ZMod p)[X]) = (27 : (ZMod p)[X]) := map_ofNat _ _
      have h6 : (C (6 : ZMod p) : (ZMod p)[X]) = (6 : (ZMod p)[X]) := map_ofNat _ _
      have h9 : (C (9 : ZMod p) : (ZMod p)[X]) = (9 : (ZMod p)[X]) := map_ofNat _ _
      have h4 : (C (4 : ZMod p) : (ZMod p)[X]) = (4 : (ZMod p)[X]) := map_ofNat _ _
      have h3 : (C (3 : ZMod p) : (ZMod p)[X]) = (3 : (ZMod p)[X]) := map_ofNat _ _
      have h23 : (C (-23 : ZMod p) : (ZMod p)[X]) = - (23 : (ZMod p)[X]) := by
        rw [map_neg, map_ofNat]
      rw [h18, h27, h6, h9, h4, h3, h23]
      ring
    calc C (-inv23) * (C (-18 : ZMod p) * X + C (27 : ZMod p)) * (X ^ 3 - X - 1) +
          C (-inv23) * (C (6 : ZMod p) * X ^ 2 - C (9 : ZMod p) * X - C (4 : ZMod p)) *
            (C (3 : ZMod p) * X ^ 2 - 1)
        = C (-inv23) * ((C (-18 : ZMod p) * X + C (27 : ZMod p)) * (X ^ 3 - X - 1) +
            (C (6 : ZMod p) * X ^ 2 - C (9 : ZMod p) * X - C (4 : ZMod p)) *
              (C (3 : ZMod p) * X ^ 2 - 1)) := by ring
      _ = C (-inv23) * C (-23 : ZMod p) := by rw [hbez]
      _ = C ((23 : ZMod p) * inv23) := by rw [← map_mul]; congr 1; ring
      _ = 1 := by rw [h23inv, map_one]
  exact not_dvd_discr_splittingField_of_separable_map f₂ hf₂_monic hsep₂ hp hsepP₂ hp₂

private noncomputable def cubicPermMulEquiv (P : Cubic ℚ) (hirr : Irreducible P.toPoly)
    (hdeg : P.toPoly.natDegree = 3) (hns : ¬ IsSquare P.discr) :
    Equiv.Perm (Fin 3) ≃* P.toPoly.Gal := by
  classical
  have hsurj := (not_isSquare_discr_iff_surjective_rootAction P hirr hdeg).mp hns
  have hbij : Function.Bijective (rootAction P.toPoly) :=
    ⟨rootAction_injective P.toPoly, hsurj⟩
  have hsep : P.toPoly.Separable := hirr.separable
  have hcard : Fintype.card (P.toPoly.rootSet P.toPoly.SplittingField) = 3 := by
    simp_rw [Polynomial.rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Polynomial.aroots_def,
      Multiset.toFinset_card_of_nodup (nodup_roots
        (Polynomial.Separable.map (f := algebraMap ℚ P.toPoly.SplittingField) hsep)),
      ← Polynomial.Splits.natDegree_eq_card_roots (SplittingField.splits P.toPoly),
      Polynomial.natDegree_map, hdeg]
  let e : P.toPoly.rootSet P.toPoly.SplittingField ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let ePerm : Equiv.Perm (P.toPoly.rootSet P.toPoly.SplittingField) ≃* Equiv.Perm (Fin 3) :=
    { toEquiv := e.permCongr
      map_mul' := fun a b => by ext x; simp [Equiv.permCongr_apply] }
  exact ePerm.symm.trans (MulEquiv.ofBijective (rootAction P.toPoly) hbij).symm

/-- The nonabelian, non-coprime direct product `S₃ × S₃` is realizable over `ℚ`, via the
compositum of the splitting fields of `X ^ 3 - 2` (ramified only at `2, 3`) and
`X ^ 3 - X - 1` (ramified only at `23`). -/
theorem isRealizable_perm_fin_three_prod_self :
    IsRealizable ℚ (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := by
  let f₁ : ℤ[X] := X ^ 3 - C 2
  let f₂ : ℤ[X] := X ^ 3 - X - 1
  let P₁ : Cubic ℚ := ⟨1, 0, 0, -2⟩
  let P₂ : Cubic ℚ := ⟨1, 0, -1, -1⟩
  have hP₁ : P₁.toPoly = f₁.map (Int.castRingHom ℚ) := by
    dsimp only [P₁, f₁, Cubic.toPoly]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have h2 : (Int.castRingHom ℚ) 2 = 2 := by norm_num
    rw [h2, C_1, C_0, C_neg]
    ring
  have hP₂ : P₂.toPoly = f₂.map (Int.castRingHom ℚ) := by
    dsimp only [P₂, f₂, Cubic.toPoly]
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, C_neg, C_1, C_0]
    ring
  have hirr₁ : Irreducible P₁.toPoly := by
    have : P₁.toPoly = X ^ 3 - C 2 := by
      dsimp only [P₁, Cubic.toPoly]; rw [C_neg, C_1, C_0]; ring
    exact this ▸ irreducible_X_pow_three_sub_two
  have hirr₂ : Irreducible P₂.toPoly := by
    have : P₂.toPoly = X ^ 3 - X - 1 := by
      dsimp only [P₂, Cubic.toPoly]; rw [C_neg, C_1, C_0]; ring
    exact this ▸ Polynomial.X_pow_sub_X_sub_one_irreducible_rat (n := 3) (by norm_num)
  have hdeg₁ : P₁.toPoly.natDegree = 3 := by
    have : P₁.toPoly = X ^ 3 - C 2 := by
      dsimp only [P₁, Cubic.toPoly]; rw [C_neg, C_1, C_0]; ring
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hdeg₂ : P₂.toPoly.natDegree = 3 := by
    have : P₂.toPoly = X ^ 3 - X - 1 := by
      dsimp only [P₂, Cubic.toPoly]; rw [C_neg, C_1, C_0]; ring
    rw [this, sub_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_X_pow]
      have : (X + 1 : ℚ[X]).natDegree ≤ 1 := by compute_degree
      omega
  have hns₁ : ¬ IsSquare P₁.discr := by rw [Cubic.discr]; norm_num
  have hns₂ : ¬ IsSquare P₂.discr := by rw [Cubic.discr]; norm_num
  haveI : NumberField (f₁.map (Int.castRingHom ℚ)).SplittingField := {}
  haveI : NumberField (f₂.map (Int.castRingHom ℚ)).SplittingField := {}
  haveI : IsGalois ℚ (f₁.map (Int.castRingHom ℚ)).SplittingField :=
    IsGalois.of_separable_splitting_field (hP₁ ▸ hirr₁.separable)
  haveI : IsGalois ℚ (f₂.map (Int.castRingHom ℚ)).SplittingField :=
    IsGalois.of_separable_splitting_field (hP₂ ▸ hirr₂.separable)
  let e₁ : Equiv.Perm (Fin 3) ≃* (f₁.map (Int.castRingHom ℚ)).Gal :=
    hP₁ ▸ cubicPermMulEquiv P₁ hirr₁ hdeg₁ hns₁
  let e₂ : Equiv.Perm (Fin 3) ≃* (f₂.map (Int.castRingHom ℚ)).Gal :=
    hP₂ ▸ cubicPermMulEquiv P₂ hirr₂ hdeg₂ hns₂
  exact isRealizable_prod_of_galois_isCoprime_discr e₁ e₂
    isCoprime_discr_x3_sub_2_and_x3_sub_x_sub_1

end InverseGalois
