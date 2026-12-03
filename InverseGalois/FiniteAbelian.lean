module

public import InverseGalois
public import InverseGalois.QuotientClosure
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Realizability of finite abelian groups over `ℚ`

This module proves that every finite abelian group (in any universe) occurs as the Galois group
of a finite Galois extension of `ℚ` — in fact, as a quotient of `(ZMod m)ˣ ≅ Gal(ℚ(ζ_m) / ℚ)`
for a single squarefree conductor `m > 0`.

## Main definitions and results

* `InverseGalois.GaloisRealization.cyclotomic`: the cyclotomic field `ℚ(ζ_n)` realizes `(ZMod n)ˣ`
  over `ℚ` for every positive integer `n`.
* `InverseGalois.isRealizable_units_zmod`: `(ZMod n)ˣ` is realizable over `ℚ` for every `n ≠ 0`.
* `InverseGalois.isRealizable_multiplicative_zmod`: the finite cyclic group
  `Multiplicative (ZMod n)` is realizable over `ℚ` for every `n ≠ 0`.
* `InverseGalois.exists_surjective_units_zmod_of_commGroup`: every finite abelian group `G`
  admits a surjective group homomorphism `(ZMod m)ˣ →* G` for some positive squarefree `m`.
* `InverseGalois.isRealizable_of_commGroup`: every finite `CommGroup` is realizable over `ℚ`.
* `InverseGalois.isRealizable_of_isMulCommutative`: every finite group satisfying
  `IsMulCommutative` is realizable over `ℚ`.
* `InverseGalois.isRealizable_of_isCyclic`: every finite cyclic group is realizable over `ℚ`.
-/

@[expose] public section

namespace InverseGalois

universe u

/-- For any positive integer `n`, the `n`-th cyclotomic field `ℚ(ζ_n)` gives a Galois
realization of `(ZMod n)ˣ` over `ℚ`. -/
noncomputable def GaloisRealization.cyclotomic (n : ℕ) [NeZero n] :
    GaloisRealization ℚ (ZMod n)ˣ :=
  letI : Algebra ℚ (CyclotomicField n ℚ) := CyclotomicField.algebra n ℚ
  { L := CyclotomicField n ℚ
    to_field := inferInstance
    to_algebra := CyclotomicField.algebra n ℚ
    to_isGalois := IsCyclotomicExtension.isGalois {n} ℚ (CyclotomicField n ℚ)
    iso := (IsCyclotomicExtension.autEquivPow (CyclotomicField n ℚ)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm }

/-- For every positive integer `n`, the unit group `(ZMod n)ˣ` is realizable over `ℚ`. -/
theorem isRealizable_units_zmod (n : ℕ) [NeZero n] : IsRealizable ℚ (ZMod n)ˣ :=
  ⟨⟨GaloisRealization.cyclotomic n⟩⟩

private theorem exists_strictMono_prime_modEq_one :
    ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, n i ≠ 0) →
      ∃ p : Fin k → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧ (∀ i, p i ≡ 1 [MOD n i])
  | 0, _, _ =>
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, n, hn => by
      obtain ⟨p', hp'_mono, hp'_prime, hp'_mod⟩ :=
        exists_strictMono_prime_modEq_one k (fun i => n i.castSucc) (fun i => hn i.castSucc)
      let M : ℕ := Finset.univ.sup p'
      obtain ⟨q, hq_prime, hMq, hq_mod⟩ := Nat.exists_prime_gt_modEq_one M (hn (Fin.last k))
      refine ⟨Fin.snoc p' q, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt (Finset.le_sup (f := p') (Finset.mem_univ i')) hMq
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
        · simpa [Fin.snoc_last] using hq_mod
        · simpa [Fin.snoc_castSucc] using hp'_mod i'

private def zmodProdRingEquivPi :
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
        RingEquiv.prodCongr (zmodProdRingEquivPi k a' ha') (RingEquiv.refl _)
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

private def zmodProdUnitsEquivPi (k : ℕ) (a : Fin k → ℕ)
    (ha : Pairwise (fun i j => (a i).Coprime (a j))) :
    (ZMod (∏ i, a i))ˣ ≃* ∀ i, (ZMod (a i))ˣ :=
  (Units.mapEquiv (zmodProdRingEquivPi k a ha).toMulEquiv).trans MulEquiv.piUnits

private theorem exists_surjective_units_zmod_prime_to_multiplicative_zmod {p d : ℕ}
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

/-- For every positive integer `n`, the finite cyclic group `Multiplicative (ZMod n)` is
realizable over `ℚ`, using a single prime cyclotomic field `ℚ(ζ_p)` with `p ≡ 1 [MOD n]`. -/
theorem isRealizable_multiplicative_zmod (n : ℕ) [NeZero n] :
    IsRealizable ℚ (Multiplicative (ZMod n)) := by
  obtain ⟨p, hp_prime, -, hp_mod⟩ := Nat.exists_prime_gt_modEq_one 0 (NeZero.ne n)
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  obtain ⟨f, hf⟩ := exists_surjective_units_zmod_prime_to_multiplicative_zmod
    hp_prime (NeZero.ne n) hp_mod
  exact isRealizable_of_surjective f hf (isRealizable_units_zmod p)

private theorem exists_surjective_units_zmod_to_pi_multiplicative_zmod (k : ℕ) (n : Fin k → ℕ)
    (hn : ∀ i, n i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ Squarefree m ∧
      ∃ f : (ZMod m)ˣ →* (∀ i : Fin k, Multiplicative (ZMod (n i))), Function.Surjective f := by
  obtain ⟨p, hp_mono, hp_prime, hp_mod⟩ := exists_strictMono_prime_modEq_one k n hn
  have hcop : Pairwise fun i j => (p i).Coprime (p j) :=
    fun i j hij => (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr (hp_mono.injective.ne hij)
  let m : ℕ := ∏ i : Fin k, p i
  have hm : 0 < m := Finset.prod_pos fun i _ => (hp_prime i).pos
  have hm_sq : Squarefree m :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun i _ j _ hij => Nat.coprime_iff_isRelPrime.mp (hcop hij))
      (fun i _ => (hp_prime i).squarefree)
  have hsurj : ∀ i : Fin k,
      ∃ g : (ZMod (p i))ˣ →* Multiplicative (ZMod (n i)), Function.Surjective g :=
    fun i => exists_surjective_units_zmod_prime_to_multiplicative_zmod
      (hp_prime i) (hn i) (hp_mod i)
  choose g hg using hsurj
  let π : (∀ i : Fin k, (ZMod (p i))ˣ) →* (∀ i : Fin k, Multiplicative (ZMod (n i))) :=
    { toFun := fun x i => g i (x i)
      map_one' := funext fun i => map_one (g i)
      map_mul' := fun x y => funext fun i => map_mul (g i) (x i) (y i) }
  have hπ : Function.Surjective π :=
    fun y => ⟨fun i => (hg i (y i)).choose, funext fun i => (hg i (y i)).choose_spec⟩
  let e := zmodProdUnitsEquivPi k p hcop
  exact ⟨m, hm, hm_sq, π.comp e.toMonoidHom, hπ.comp e.surjective⟩

/-- Every finite abelian group `G` (in any universe) is a quotient of `(ZMod m)ˣ` for some
positive squarefree integer `m`. -/
theorem exists_surjective_units_zmod_of_commGroup {G : Type u} [CommGroup G] [Finite G] :
    ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ ∃ f : (ZMod m)ˣ →* G, Function.Surjective f := by
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reindex : (∀ i : ι, Multiplicative (ZMod (n i))) ≃*
      (∀ j : Fin (Fintype.card ι), Multiplicative (ZMod (n (σ.symm j)))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (n i))) σ with
      map_mul' := fun _ _ => rfl }
  have hn' : ∀ j : Fin (Fintype.card ι), n (σ.symm j) ≠ 0 :=
    fun j => Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn (σ.symm j)))
  obtain ⟨m, hm, hm_sq, f, hf⟩ :=
    exists_surjective_units_zmod_to_pi_multiplicative_zmod (Fintype.card ι) (fun j => n (σ.symm j)) hn'
  let e' : (∀ j : Fin (Fintype.card ι), Multiplicative (ZMod (n (σ.symm j)))) ≃* G :=
    reindex.symm.trans e.symm
  exact ⟨m, hm, hm_sq, e'.toMonoidHom.comp f, e'.surjective.comp hf⟩

/-- Every finite abelian group (in any universe) is realizable as a Galois group over `ℚ`. -/
theorem isRealizable_of_commGroup {G : Type u} [CommGroup G] [Finite G] :
    IsRealizable ℚ G := by
  obtain ⟨m, hm, -, f, hf⟩ := exists_surjective_units_zmod_of_commGroup (G := G)
  have : NeZero m := ⟨hm.ne'⟩
  exact isRealizable_of_surjective f hf (isRealizable_units_zmod m)

/-- Every finite group satisfying `IsMulCommutative` (in any universe) is realizable over `ℚ`. -/
theorem isRealizable_of_isMulCommutative {G : Type u} [Group G] [IsMulCommutative G] [Finite G] :
    IsRealizable ℚ G := by
  let : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  exact isRealizable_of_commGroup

/-- Every finite cyclic group (in any universe) is realizable over `ℚ`. -/
theorem isRealizable_of_isCyclic {G : Type u} [Group G] [IsCyclic G] [Finite G] :
    IsRealizable ℚ G :=
  isRealizable_of_isMulCommutative

end InverseGalois
