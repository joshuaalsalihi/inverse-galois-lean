/-
Copyright (c) 2026 The InverseGalois project contributors.
Released under the Apache License 2.0 (see LICENSE).
-/
module

public import InverseGalois
public import InverseGalois.QuotientClosure
public import InverseGalois.FiniteAbelian
public import InverseGalois.FrobeniusBridge
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Every finite symmetric group is a Galois group over `ℚ`

This module proves

* `InverseGalois.isRealizable_perm_fin`: `Equiv.Perm (Fin n)` is realizable over `ℚ` for every `n`;
* `InverseGalois.isRealizable_symmetric`: `S ≃ S` is realizable over `ℚ` for every finite type `S`.

## Method

The classical argument via Dedekind's theorem, for `n ≥ 3`:

1. Choose monic polynomials `f₂, f₃, f₅` of degree `n` over `𝔽₂, 𝔽₃, 𝔽₅` with factorization
   types: `f₂` irreducible; `f₃ = X · g` with `g` irreducible of degree `n - 1`; and `f₅` an
   irreducible quadratic times an irreducible factor of odd degree `m` (times `X` if `n` is
   even). Irreducible polynomials of each degree come from `GaloisField`.
2. Lift them to monic integer polynomials `F₂, F₃, F₅` and set `f = -15 F₂ + 10 F₃ + 6 F₅`, which
   is monic and reduces to `f_p` modulo `p` for `p = 2, 3, 5`.
3. `f` is irreducible over `ℚ` because `f mod 2` is, so its Galois group is transitive on the
   roots. Dedekind's theorem (`InverseGalois.exists_frobenius_cycleType_eq_factorizationType`)
   supplies an `(n - 1)`-cycle (from `p = 3`) and an element of cycle type `{2, m}` with `m` odd,
   whose `m`-th power is a swap (from `p = 5`).
4. A transitive permutation group containing a cycle that fixes exactly one point is
   `2`-transitive, hence primitive; by Jordan's theorem
   (`Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`) a primitive group containing a
   swap is the full symmetric group.

The cases `n ≤ 2` are handled directly: `Perm (Fin 0)` and `Perm (Fin 1)` are trivial and
`Perm (Fin 2)` is cyclic.

This proof was written independently (clean-room): its author did not consult any earlier Lean
proof of this theorem, and it does not use the `X ^ n - X - 1` method.
-/

@[expose] public section

namespace InverseGalois

open Polynomial Equiv

universe u

namespace SymmetricGroupsAux

/-! ## Part 1: permutation group theory -/

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- A transitive subgroup of `Perm α` containing a cycle that moves all but one point is
`2`-transitive. -/
theorem isTwoPretransitive_of_cycle (H : Subgroup (Perm α)) [MulAction.IsPretransitive H α]
    {σ : Perm α} (hσH : σ ∈ H) (hσ : σ.IsCycle) (z : α)
    (hz : ∀ x, σ x = x ↔ x = z) :
    MulAction.IsMultiplyPretransitive H α 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq H a z
  obtain ⟨g₂, hg₂⟩ := MulAction.exists_smul_eq H c z
  have hb : g₁ • b ≠ z := by
    intro h
    exact hab (MulAction.injective g₁ (hg₁.trans h.symm))
  have hd : g₂ • d ≠ z := by
    intro h
    exact hcd (MulAction.injective g₂ (hg₂.trans h.symm))
  have hb' : σ (g₁ • b) ≠ g₁ • b := fun h => hb ((hz _).mp h)
  have hd' : σ (g₂ • d) ≠ g₂ • d := fun h => hd ((hz _).mp h)
  obtain ⟨k, hk⟩ := hσ.exists_pow_eq hb' hd'
  let s : H := ⟨σ, hσH⟩ ^ k
  have hs : ∀ x, s • x = (σ ^ k) x := fun x => rfl
  have hsz : s • z = z := by
    rw [hs]
    exact (Perm.pow_apply_eq_self_of_apply_eq_self ((hz z).mpr rfl) k)
  refine ⟨g₂⁻¹ * s * g₁, ?_, ?_⟩
  · rw [mul_smul, mul_smul, hg₁, hsz, ← hg₂, inv_smul_smul]
  · rw [mul_smul, mul_smul, hs, hk, inv_smul_smul]

/-- A transitive subgroup of `Perm α` that contains a swap and a cycle moving all but one
point is the whole permutation group. -/
theorem eq_top_of_cycle_of_swap (H : Subgroup (Perm α)) [MulAction.IsPretransitive H α]
    {σ τ : Perm α} (hσH : σ ∈ H) (hσ : σ.IsCycle) (z : α) (hz : ∀ x, σ x = x ↔ x = z)
    (hτH : τ ∈ H) (hτ : τ.IsSwap) : H = ⊤ :=
  Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (MulAction.isPreprimitive_of_is_two_pretransitive
      (isTwoPretransitive_of_cycle H hσH hσ z hz)) τ hτ hτH

/-- If `σ` has cycle type `{2, m}` with `m` odd, then `σ ^ m` is a swap. -/
theorem isSwap_pow_of_cycleType {σ : Perm α} {m : ℕ} (hm : Odd m)
    (h : σ.cycleType = {2, m}) : (σ ^ m).IsSwap := by
  have h2 : 2 ∈ σ.cycleType := by rw [h]; simp
  obtain ⟨c, τ, rfl, hdisj, hc, hcard⟩ := Perm.mem_cycleType_iff.mp h2
  have hcswap : c.IsSwap := Perm.card_support_eq_two.mp hcard
  have hτ : τ.cycleType = {m} := by
    have := hdisj.cycleType_mul
    rw [h, hc.cycleType, hcard] at this
    have h' : ({2, m} : Multiset ℕ) = {2} + {m} := rfl
    rw [h'] at this
    exact (add_left_cancel this).symm
  have hτm : τ ^ m = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, hτ]
    simp
  have hc2 : c ^ 2 = 1 := by
    obtain ⟨x, y, hxy, rfl⟩ := hcswap
    rw [pow_two, swap_mul_self]
  have hcm : c ^ m = c := by
    obtain ⟨k, rfl⟩ := hm
    rw [pow_succ, pow_mul, hc2, one_pow, one_mul]
  rw [(hdisj.commute).mul_pow, hcm, hτm, mul_one]
  exact hcswap


/-! ## Part 2: polynomials over finite fields -/

/-- Over `ZMod p` there is a monic irreducible polynomial of every positive degree, and it can be
chosen different from `X`. -/
theorem exists_monic_irreducible (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : d ≠ 0) :
    ∃ g : (ZMod p)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = d ∧ g ≠ X := by
  classical
  rcases eq_or_ne d 1 with rfl | hd1
  · refine ⟨X + C 1, monic_X_add_C 1, irreducible_of_degree_eq_one (degree_X_add_C 1),
      natDegree_X_add_C 1, ?_⟩
    intro h
    have := congrArg (coeff · 0) h
    simp at this
  · obtain ⟨a, ha⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p d)
    have hint : IsIntegral (ZMod p) a := Algebra.IsIntegral.isIntegral a
    have hdeg : (minpoly (ZMod p) a).natDegree = d := by
      rw [← IntermediateField.adjoin.finrank hint, ha, IntermediateField.finrank_top',
        GaloisField.finrank p hd]
    refine ⟨minpoly (ZMod p) a, minpoly.monic hint, minpoly.irreducible hint, hdeg, ?_⟩
    intro h
    rw [h, natDegree_X] at hdeg
    exact hd1 hdeg.symm

theorem normalizedFactors_monic_irreducible {K : Type*} [Field K] [DecidableEq K] {g : K[X]}
    (hm : g.Monic) (hi : Irreducible g) :
    UniqueFactorizationMonoid.normalizedFactors g = {g} := by
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hi, hm.normalize_eq_self]

/-- A polynomial over a perfect field whose normalized factors are pairwise distinct is
separable. -/
theorem separable_of_nodup {K : Type*} [Field K] [PerfectField K] [DecidableEq K] {g : K[X]}
    (h0 : g ≠ 0) (h : (UniqueFactorizationMonoid.normalizedFactors g).Nodup) : g.Separable :=
  PerfectField.separable_iff_squarefree.mpr
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors h0).mpr h)

/-! ## Part 3: from Frobenius cycle types to the full symmetric group -/

/-- The splitting field of a separable polynomial over `ℚ` realizes its Galois group. -/
theorem isRealizable_gal {f : ℚ[X]} (hsep : f.Separable) : IsRealizable ℚ f.Gal :=
  ⟨⟨{ L := f.SplittingField
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := IsGalois.of_separable_splitting_field hsep
      iso := MulEquiv.refl _ }⟩⟩

/-- An irreducible polynomial `f` of degree `n` over `ℚ` whose Galois group contains, acting on
the roots, a cycle of length `n - 1` and a swap, realizes `Perm (Fin n)`. -/
theorem isRealizable_perm_fin_of_cycle_of_swap {f : ℚ[X]} {n : ℕ} (hirr : Irreducible f)
    (hdeg : f.natDegree = n) (hn : 1 ≤ n)
    [DecidableEq (f.rootSet f.SplittingField)]
    (hσ : ∃ φ : f.Gal, (rootAction f φ).cycleType = {n - 1})
    (hτ : ∃ φ : f.Gal, (rootAction f φ).IsSwap) :
    IsRealizable ℚ (Perm (Fin n)) := by
  have hsep : f.Separable := hirr.separable
  have hcard : Fintype.card (f.rootSet f.SplittingField) = n := by
    rw [← hdeg]
    exact card_rootSet_eq_natDegree hsep (SplittingField.splits f)
  let H : Subgroup (Perm (f.rootSet f.SplittingField)) := (rootAction f).range
  have : MulAction.IsPretransitive H (f.rootSet f.SplittingField) := by
    refine ⟨fun x y => ?_⟩
    have hx := minpoly.eq_of_irreducible hirr (mem_rootSet.mp x.2).2
    have hy := minpoly.eq_of_irreducible hirr (mem_rootSet.mp y.2).2
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (hy.symm.trans hx)
    refine ⟨⟨rootAction f g, g, rfl⟩, Subtype.ext ?_⟩
    exact hg
  obtain ⟨φ, hφ⟩ := hσ
  obtain ⟨ψ, hψ⟩ := hτ
  let σ := rootAction f φ
  have hσcyc : σ.IsCycle := by
    rw [← Perm.card_cycleType_eq_one, hφ]
    rfl
  have hsupp : σ.support.card = n - 1 := by
    rw [← Perm.sum_cycleType, hφ]
    simp
  have hcompl : σ.supportᶜ.card = 1 := by
    rw [Finset.card_compl, hsupp, hcard]
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl
  have hfix : ∀ x, σ x = x ↔ x = z := by
    intro x
    have := Finset.ext_iff.mp hz x
    simp only [Finset.mem_compl, Perm.mem_support, ne_eq, not_not,
      Finset.mem_singleton] at this
    exact this
  have htop : H = ⊤ :=
    eq_top_of_cycle_of_swap H ⟨φ, rfl⟩ hσcyc z hfix ⟨ψ, rfl⟩ hψ
  have hsurj : Function.Surjective (rootAction f) := MonoidHom.range_eq_top.mp htop
  have hinj : Function.Injective (rootAction f) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply Polynomial.Gal.ext
    intro x hx
    have := congrArg (fun π : Perm (f.rootSet f.SplittingField) => (π ⟨x, hx⟩ : f.SplittingField)) hg
    exact this
  let e : f.Gal ≃* Perm (f.rootSet f.SplittingField) := MulEquiv.ofBijective (rootAction f) ⟨hinj, hsurj⟩
  let e' : Perm (f.rootSet f.SplittingField) ≃* Perm (Fin n) := (Fintype.equivFinOfCardEq hcard).permCongrHom
  exact isRealizable_of_mulEquiv (e.trans e') (isRealizable_gal hsep)

/-! ## Part 4: the prescribed reductions modulo `2`, `3` and `5` -/

theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

attribute [local instance] fact_prime_five

/-- Modulo `3`: a monic separable polynomial of degree `n` whose factorization type is a single
factor of degree `n - 1` together with a linear factor. -/
theorem exists_mod_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ f₃ : (ZMod 3)[X], f₃.Monic ∧ f₃.natDegree = n ∧ f₃.Separable ∧
      ((UniqueFactorizationMonoid.normalizedFactors f₃).map natDegree).filter (2 ≤ ·) =
        {n - 1} := by
  classical
  obtain ⟨g, hgm, hgi, hgd, hgX⟩ := exists_monic_irreducible 3 (d := n - 1) (by omega)
  have hnf : UniqueFactorizationMonoid.normalizedFactors (X * g) = {X} + {g} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul X_ne_zero hgi.ne_zero,
      normalizedFactors_monic_irreducible monic_X irreducible_X,
      normalizedFactors_monic_irreducible hgm hgi]
  refine ⟨X * g, monic_X.mul hgm, ?_, ?_, ?_⟩
  · rw [(monic_X).natDegree_mul hgm, natDegree_X, hgd]
    omega
  · refine separable_of_nodup (mul_ne_zero X_ne_zero hgi.ne_zero) ?_
    rw [hnf]
    simpa [Multiset.nodup_cons] using hgX.symm
  · rw [hnf]
    have h2 : ¬ 2 ≤ 1 := by omega
    have h3 : 2 ≤ n - 1 := by omega
    simp [natDegree_X, hgd, h2, h3]

/-- Modulo `5`: a monic separable polynomial of degree `n` whose factorization type is an
irreducible quadratic together with factors of degree `m` (odd) and at most one linear factor. -/
theorem exists_mod_five {n : ℕ} (hn : 3 ≤ n) :
    ∃ f₅ : (ZMod 5)[X], f₅.Monic ∧ f₅.natDegree = n ∧ f₅.Separable ∧
      (((UniqueFactorizationMonoid.normalizedFactors f₅).map natDegree).filter (2 ≤ ·) = {2} ∨
        ∃ m, Odd m ∧
          ((UniqueFactorizationMonoid.normalizedFactors f₅).map natDegree).filter (2 ≤ ·) =
            {2, m}) := by
  classical
  obtain ⟨q, hqm, hqi, hqd, -⟩ := exists_monic_irreducible 5 (d := 2) (by omega)
  -- the filtered degree multiset `{2, m}` (or `{2}` if `m = 1`)
  have hfilter : ∀ m : ℕ, Odd m →
      (Multiset.filter (2 ≤ ·) ({2, m} : Multiset ℕ) = {2} ∨
        ∃ m', Odd m' ∧ Multiset.filter (2 ≤ ·) ({2, m} : Multiset ℕ) = {2, m'}) := by
    intro m hm
    rcases Nat.lt_or_ge m 2 with h | h
    · left
      have : m = 1 := by obtain ⟨k, rfl⟩ := hm; omega
      subst this
      decide
    · right
      refine ⟨m, hm, ?_⟩
      rw [Multiset.filter_eq_self]
      intro a ha
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      omega
  rcases Nat.even_or_odd n with hev | hodd
  · -- `n` even, `n ≥ 4`: `q * h * X` with `deg h = n - 3`
    have hn4 : 4 ≤ n := by obtain ⟨k, hk⟩ := hev; omega
    have hm : Odd (n - 3) := by
      obtain ⟨k, hk⟩ := hev
      exact ⟨k - 2, by omega⟩
    obtain ⟨h, hhm, hhi, hhd, hhX⟩ := exists_monic_irreducible 5 (d := n - 3) (by omega)
    have hqh : q ≠ h := by
      intro e; rw [e, hhd] at hqd; obtain ⟨k, hk⟩ := hm; omega
    have hqX : q ≠ X := by
      intro e; rw [e, natDegree_X] at hqd; omega
    have hnf : UniqueFactorizationMonoid.normalizedFactors (q * h * X) = {q} + {h} + {X} := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul
          (mul_ne_zero hqi.ne_zero hhi.ne_zero) X_ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_mul hqi.ne_zero hhi.ne_zero,
        normalizedFactors_monic_irreducible hqm hqi, normalizedFactors_monic_irreducible hhm hhi,
        normalizedFactors_monic_irreducible monic_X irreducible_X]
    refine ⟨q * h * X, (hqm.mul hhm).mul monic_X, ?_, ?_, ?_⟩
    · rw [(hqm.mul hhm).natDegree_mul monic_X, hqm.natDegree_mul hhm, hqd, hhd, natDegree_X]
      obtain ⟨k, hk⟩ := hev
      omega
    · refine separable_of_nodup
        (mul_ne_zero (mul_ne_zero hqi.ne_zero hhi.ne_zero) X_ne_zero) ?_
      rw [hnf]
      simp [Multiset.nodup_cons, hqh, hqX, hhX]
    · rw [hnf]
      have : Multiset.filter (2 ≤ ·)
          (Multiset.map natDegree ({q} + {h} + {X} : Multiset (ZMod 5)[X])) =
          Multiset.filter (2 ≤ ·) ({2, n - 3} : Multiset ℕ) := by
        simp [hqd, hhd, natDegree_X]
        rfl
      rw [this]
      exact hfilter _ hm
  · -- `n` odd: `q * h` with `deg h = n - 2`
    have hm : Odd (n - 2) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k - 1, by omega⟩
    obtain ⟨h, hhm, hhi, hhd, -⟩ := exists_monic_irreducible 5 (d := n - 2) (by omega)
    have hqh : q ≠ h := by
      intro e; rw [e, hhd] at hqd; obtain ⟨k, hk⟩ := hm; omega
    have hnf : UniqueFactorizationMonoid.normalizedFactors (q * h) = {q} + {h} := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hqi.ne_zero hhi.ne_zero,
        normalizedFactors_monic_irreducible hqm hqi, normalizedFactors_monic_irreducible hhm hhi]
    refine ⟨q * h, hqm.mul hhm, ?_, ?_, ?_⟩
    · rw [hqm.natDegree_mul hhm, hqd, hhd]
      omega
    · refine separable_of_nodup (mul_ne_zero hqi.ne_zero hhi.ne_zero) ?_
      rw [hnf]
      simpa [Multiset.nodup_cons] using hqh
    · rw [hnf]
      have : Multiset.map natDegree ({q} + {h} : Multiset (ZMod 5)[X]) = {2, n - 2} := by
        simp [hqd, hhd]
      rw [this]
      exact hfilter _ hm

/-! ## Part 5: assembly -/

/-- A monic polynomial over `ZMod p` lifts to a monic integer polynomial of the same degree. -/
theorem exists_monic_lift {p : ℕ} (g : (ZMod p)[X]) (hg : g.Monic) :
    ∃ G : ℤ[X], G.map (Int.castRingHom (ZMod p)) = g ∧ G.natDegree = g.natDegree ∧ G.Monic :=
  lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective ZMod.intCast_surjective g) hg

/-- Every symmetric group `Perm (Fin n)` with `n ≥ 3` is a Galois group over `ℚ`. -/
theorem isRealizable_perm_fin_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    IsRealizable ℚ (Perm (Fin n)) := by
  classical
  obtain ⟨f₂, h2m, h2i, h2d, -⟩ := exists_monic_irreducible 2 (d := n) (by omega)
  obtain ⟨f₃, h3m, h3d, h3s, h3c⟩ := exists_mod_three hn
  obtain ⟨f₅, h5m, h5d, h5s, h5c⟩ := exists_mod_five hn
  obtain ⟨F₂, hF2, hF2d, hF2m⟩ := exists_monic_lift f₂ h2m
  obtain ⟨F₃, hF3, hF3d, hF3m⟩ := exists_monic_lift f₃ h3m
  obtain ⟨F₅, hF5, hF5d, hF5m⟩ := exists_monic_lift f₅ h5m
  -- Chinese remainder: `-15 ≡ 1 (mod 2)`, `10 ≡ 1 (mod 3)`, `6 ≡ 1 (mod 5)`, and
  -- `-15 + 10 + 6 = 1`.
  let f : ℤ[X] := C (-15) * F₂ + C 10 * F₃ + C 6 * F₅
  have hfle : f.natDegree ≤ n := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · exact (natDegree_C_mul_le _ _).trans (by rw [hF2d, h2d])
    · exact (natDegree_C_mul_le _ _).trans (by rw [hF3d, h3d])
    · exact (natDegree_C_mul_le _ _).trans (by rw [hF5d, h5d])
  have hc2 : F₂.coeff n = 1 := by rw [← h2d, ← hF2d]; exact hF2m.coeff_natDegree
  have hc3 : F₃.coeff n = 1 := by rw [← h3d, ← hF3d]; exact hF3m.coeff_natDegree
  have hc5 : F₅.coeff n = 1 := by rw [← h5d, ← hF5d]; exact hF5m.coeff_natDegree
  have hfmon : f.Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one n hfle ?_
    simp only [f, coeff_add, coeff_C_mul, hc2, hc3, hc5]
    norm_num
  have hmap : ∀ (p : ℕ) (a b c : ZMod p),
      ((Int.castRingHom (ZMod p)) (-15) = a) → ((Int.castRingHom (ZMod p)) 10 = b) →
      ((Int.castRingHom (ZMod p)) 6 = c) →
      f.map (Int.castRingHom (ZMod p)) =
        C a * F₂.map (Int.castRingHom (ZMod p)) + C b * F₃.map (Int.castRingHom (ZMod p)) +
          C c * F₅.map (Int.castRingHom (ZMod p)) := by
    intro p a b c ha hb hc
    simp only [f, Polynomial.map_add, Polynomial.map_mul, map_C, ha, hb, hc]
  have hmap2 : f.map (Int.castRingHom (ZMod 2)) = f₂ := by
    rw [hmap 2 1 0 0 (by decide) (by decide) (by decide), hF2]
    simp
  have hmap3 : f.map (Int.castRingHom (ZMod 3)) = f₃ := by
    rw [hmap 3 0 1 0 (by decide) (by decide) (by decide), hF3]
    simp
  have hmap5 : f.map (Int.castRingHom (ZMod 5)) = f₅ := by
    rw [hmap 5 0 0 1 (by decide) (by decide) (by decide), hF5]
    simp
  -- irreducibility over `ℚ`, from irreducibility modulo `2` and Gauss's lemma
  have hirrZ : Irreducible f :=
    Monic.irreducible_of_irreducible_map (φ := Int.castRingHom (ZMod 2)) f hfmon
      (by rw [hmap2]; exact h2i)
  have hirrQ : Irreducible (f.map (Int.castRingHom ℚ)) := by
    have := (hfmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirrZ
    rwa [algebraMap_int_eq] at this
  have hdegQ : (f.map (Int.castRingHom ℚ)).natDegree = n := by
    have h1 := hfmon.natDegree_map (Int.castRingHom ℚ)
    have h2 := hfmon.natDegree_map (Int.castRingHom (ZMod 2))
    rw [hmap2, h2d] at h2
    rw [h1, ← h2]
  -- the Frobenius elements at `3` and `5`
  obtain ⟨φ, hφ⟩ := exists_frobenius_cycleType_eq_factorizationType hfmon hirrQ (p := 3)
    (by rw [hmap3]; exact h3s)
  obtain ⟨ψ, hψ⟩ := exists_frobenius_cycleType_eq_factorizationType hfmon hirrQ (p := 5)
    (by rw [hmap5]; exact h5s)
  rw [hmap3, h3c] at hφ
  rw [hmap5] at hψ
  refine isRealizable_perm_fin_of_cycle_of_swap hirrQ hdegQ (by omega) ⟨φ, hφ⟩ ?_
  rcases h5c with h | ⟨m, hm, h⟩
  · exact ⟨ψ, Perm.isSwap_iff_cycleType.mpr (hψ.trans h)⟩
  · exact ⟨ψ ^ m, by rw [map_pow]; exact isSwap_pow_of_cycleType hm (hψ.trans h)⟩

end SymmetricGroupsAux

open SymmetricGroupsAux in
/-- Every finite symmetric group `Perm (Fin n)` is a Galois group over `ℚ`. -/
theorem isRealizable_perm_fin (n : ℕ) : IsRealizable ℚ (Equiv.Perm (Fin n)) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · exact isRealizable_trivial
    · exact isRealizable_trivial
    · have : IsCyclic (Equiv.Perm (Fin 2)) :=
        isCyclic_of_prime_card (p := 2) (by simp [Fintype.card_perm])
      exact isRealizable_of_isCyclic
  · exact isRealizable_perm_fin_of_three_le h

/-- The group of permutations of any finite type is a Galois group over `ℚ`. -/
theorem isRealizable_symmetric {S : Type u} [Fintype S] : IsRealizable ℚ (S ≃ S) :=
  isRealizable_of_mulEquiv (Fintype.equivFin S).permCongrHom.symm
    (isRealizable_perm_fin (Fintype.card S))

end InverseGalois
