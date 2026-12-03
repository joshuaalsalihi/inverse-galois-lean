module

public import InverseGalois
public import InverseGalois.QuotientClosure
public import InverseGalois.DirectProducts
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hilbert's Irreducibility Theorem over `ℚ` and Specialization of `ℚ(T)`-Galois Realizations

This module formalizes:
1. **Algebraic specialization bridge (Milestone 1):** Every Galois realization of a finite group `G`
   over `RatFunc ℚ` yields a monic polynomial `P(T, X) ∈ ℤ[T][X]` irreducible over `ℚ(T)` and a
   nonzero exclusion polynomial `E(T) ∈ ℤ[T]` such that for every `t₀ ∈ ℤ` with `E(t₀) ≠ 0` and
   `P(t₀, X)` irreducible over `ℚ`, the stem field `AdjoinRoot (P(t₀, X))` is a Galois realization
   of `G` over `ℚ`.
2. **1-variable Hilbert's Irreducibility Theorem over `ℚ` (Milestone 2):** For finitely many monic
   irreducible polynomials `f₁, …, fₖ ∈ ℤ[T][X]` and nonzero `E ∈ ℤ[T]`, infinitely many `t₀ ∈ ℤ`
   satisfy `E(t₀) ≠ 0` and keep every `fᵢ(t₀, X)` irreducible over `ℚ`.
3. **Main bridge & regularity upgrade (Milestone 3):** `IsRealizable (RatFunc ℚ) G → IsRealizable ℚ G`,
   `IsRegularRealizable`, linearly disjoint specialization against any finite extension `M / ℚ`,
   direct products with a regular factor, and arbitrary finite direct powers.
-/

set_option linter.style.haveILetI false

@[expose] public section

namespace InverseGalois

open Polynomial IntermediateField

universe u v w

/-! ## Section 1: Bivariate polynomial maps and clearing denominators in `RatFunc ℚ` -/

/-- The canonical injective ring homomorphism `ℤ[T] →+* RatFunc ℚ`. -/
noncomputable def intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Interpret a bivariate polynomial `P ∈ ℤ[T][X]` as a polynomial in `(RatFunc ℚ)[X]`. -/
noncomputable def toRatFuncPoly (P : ℤ[X][X]) : (RatFunc ℚ)[X] :=
  P.map intPolyToRatFunc

/-- Evaluate `T ↦ t₀` in `ℤ[T] →+* ℚ`. -/
noncomputable def evalIntToRat (t₀ : ℤ) : ℤ[X] →+* ℚ :=
  (Int.castRingHom ℚ).comp (Polynomial.evalRingHom t₀)

/-- Specialize the inner variable `T ↦ t₀` of `P ∈ ℤ[T][X]` to obtain a polynomial in `ℤ[X]`. -/
noncomputable def specializeInt (P : ℤ[X][X]) (t₀ : ℤ) : ℤ[X] :=
  P.map (Polynomial.evalRingHom t₀)

/-- Specialize the inner variable `T ↦ t₀` of `P ∈ ℤ[T][X]` to obtain a polynomial in `ℚ[X]`. -/
noncomputable def specializeRat (P : ℤ[X][X]) (t₀ : ℤ) : ℚ[X] :=
  P.map (evalIntToRat t₀)

theorem evalIntToRat_apply (t₀ : ℤ) (p : ℤ[X]) :
    evalIntToRat t₀ p = ((p.eval t₀ : ℤ) : ℚ) := rfl

theorem specializeRat_eq_map_specializeInt (P : ℤ[X][X]) (t₀ : ℤ) :
    specializeRat P t₀ = (specializeInt P t₀).map (Int.castRingHom ℚ) := by
  simp only [specializeRat, specializeInt, evalIntToRat, Polynomial.map_map]

theorem intPolyToRatFunc_injective : Function.Injective intPolyToRatFunc := by
  unfold intPolyToRatFunc
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

theorem toRatFuncPoly_injective : Function.Injective toRatFuncPoly :=
  Polynomial.map_injective intPolyToRatFunc intPolyToRatFunc_injective

theorem toRatFuncPoly_monic {P : ℤ[X][X]} (hP : P.Monic) : (toRatFuncPoly P).Monic :=
  hP.map intPolyToRatFunc

theorem specializeInt_monic {P : ℤ[X][X]} (hP : P.Monic) (t₀ : ℤ) :
    (specializeInt P t₀).Monic :=
  hP.map (Polynomial.evalRingHom t₀)

theorem specializeRat_monic {P : ℤ[X][X]} (hP : P.Monic) (t₀ : ℤ) :
    (specializeRat P t₀).Monic :=
  hP.map (evalIntToRat t₀)

theorem toRatFuncPoly_natDegree {P : ℤ[X][X]} (hP : P.Monic) :
    (toRatFuncPoly P).natDegree = P.natDegree :=
  hP.natDegree_map intPolyToRatFunc

theorem specializeInt_natDegree {P : ℤ[X][X]} (hP : P.Monic) (t₀ : ℤ) :
    (specializeInt P t₀).natDegree = P.natDegree :=
  hP.natDegree_map (Polynomial.evalRingHom t₀)

theorem specializeRat_natDegree {P : ℤ[X][X]} (hP : P.Monic) (t₀ : ℤ) :
    (specializeRat P t₀).natDegree = P.natDegree :=
  hP.natDegree_map (evalIntToRat t₀)

/-- Every polynomial `p ∈ ℚ[X]` can be scaled by a positive natural number into the image of `ℤ[X]`. -/
theorem exists_nat_mul_eq_map_intPoly (p : ℚ[X]) :
    ∃ (m : ℕ) (q : ℤ[X]), 0 < m ∧ Polynomial.C (m : ℚ) * p = q.map (Int.castRingHom ℚ) := by
  classical
  let m : ℕ := ∏ k ∈ p.support, (p.coeff k).den
  have hm_pos : 0 < m := Finset.prod_pos fun k _ => (p.coeff k).pos
  have hdvd : ∀ k : ℕ, (p.coeff k).den ∣ m := by
    intro k
    by_cases hk : k ∈ p.support
    · exact Finset.dvd_prod_of_mem (fun i => (p.coeff i).den) hk
    · have hc : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [hc, Rat.den_zero]
      exact one_dvd m
  have hex : ∀ k : ℕ, ∃ z : ℤ, ((m : ℚ) * p.coeff k) = (z : ℚ) := by
    intro k
    obtain ⟨c, hc⟩ := hdvd k
    refine ⟨(c : ℤ) * (p.coeff k).num, ?_⟩
    have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_nz
    have hmul_den : ((p.coeff k).den : ℚ) * p.coeff k = ((p.coeff k).num : ℚ) := by
      have hrat := Rat.num_div_den (p.coeff k)
      calc ((p.coeff k).den : ℚ) * p.coeff k
          = ((p.coeff k).den : ℚ) * (((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ)) := by
            rw [hrat]
        _ = ((p.coeff k).num : ℚ) := mul_div_cancel₀ _ hden_ne
    calc (m : ℚ) * p.coeff k
        = ((p.coeff k).den * c : ℕ) * p.coeff k := by rw [hc]
      _ = (c : ℚ) * (((p.coeff k).den : ℚ) * p.coeff k) := by push_cast; ring
      _ = (c : ℚ) * ((p.coeff k).num : ℚ) := by rw [hmul_den]
      _ = (((c : ℤ) * (p.coeff k).num : ℤ) : ℚ) := by push_cast; ring
  choose z hz using hex
  let q : ℤ[X] := ∑ k ∈ p.support, Polynomial.monomial k (z k)
  refine ⟨m, q, hm_pos, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  change (m : ℚ) * p.coeff k = ((q.coeff k : ℤ) : ℚ)
  rw [hz k]
  congr 1
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro b _ hbk; simp only [hbk, ↓reduceIte]
    · intro hnk; exact absurd hk hnk
  · rw [Finset.sum_eq_zero]
    · have hc : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      have hz0 : (z k : ℚ) = 0 := by rw [← hz k, hc, mul_zero]
      exact Int.cast_injective hz0
    · intro b hb
      have hbk : b ≠ k := fun h => hk (h ▸ hb)
      simp only [hbk, ↓reduceIte]

/-- Every element of `RatFunc ℚ` is a quotient of two polynomials in `ℤ[T]`, with nonzero denominator. -/
theorem exists_intPoly_mul_eq (x : RatFunc ℚ) :
    ∃ (d a : ℤ[X]), d ≠ 0 ∧ intPolyToRatFunc d * x = intPolyToRatFunc a := by
  obtain ⟨m₁, a₁, hm₁, ha₁⟩ := exists_nat_mul_eq_map_intPoly x.num
  obtain ⟨m₂, d₂, hm₂, hd₂⟩ := exists_nat_mul_eq_map_intPoly x.denom
  let d : ℤ[X] := Polynomial.C (m₁ : ℤ) * d₂
  let a : ℤ[X] := Polynomial.C (m₂ : ℤ) * a₁
  have hd_map : d.map (Int.castRingHom ℚ) = Polynomial.C ((m₁ * m₂ : ℕ) : ℚ) * x.denom := by
    dsimp only [d]
    rw [Polynomial.map_mul, Polynomial.map_C, ← hd₂]
    have hcast : (Int.castRingHom ℚ) (m₁ : ℤ) = (m₁ : ℚ) := by simp
    rw [hcast, Nat.cast_mul, Polynomial.C_mul]
    ring
  have ha_map : a.map (Int.castRingHom ℚ) = Polynomial.C ((m₁ * m₂ : ℕ) : ℚ) * x.num := by
    dsimp only [a]
    rw [Polynomial.map_mul, Polynomial.map_C, ← ha₁]
    have hcast : (Int.castRingHom ℚ) (m₂ : ℤ) = (m₂ : ℚ) := by simp
    rw [hcast, Nat.cast_mul, Polynomial.C_mul]
    ring
  have hm_ne : Polynomial.C ((m₁ * m₂ : ℕ) : ℚ) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos hm₁ hm₂).ne'
  have hd_ne : d ≠ 0 := by
    intro h0
    have hmap0 : d.map (Int.castRingHom ℚ) = 0 := by rw [h0, Polynomial.map_zero]
    rw [hd_map] at hmap0
    exact (mul_ne_zero hm_ne (RatFunc.denom_ne_zero x)) hmap0
  refine ⟨d, a, hd_ne, ?_⟩
  change algebraMap ℚ[X] (RatFunc ℚ) (d.map (Int.castRingHom ℚ)) * x =
    algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ))
  rw [hd_map, ha_map, map_mul, map_mul, mul_assoc]
  have hnd : algebraMap ℚ[X] (RatFunc ℚ) x.denom * x = algebraMap ℚ[X] (RatFunc ℚ) x.num := by
    have hdiv := RatFunc.num_div_denom x
    have hdn : algebraMap ℚ[X] (RatFunc ℚ) x.denom ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ))
        (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr (RatFunc.denom_ne_zero x)
    conv_lhs => rhs; rw [← hdiv]
    rw [mul_div_cancel₀ _ hdn]
  rw [hnd]

/-- Any finite family of elements of `RatFunc ℚ` has a single nonzero common denominator in `ℤ[T]`. -/
theorem exists_common_denom_intPoly {ι : Type*} [Finite ι] (f : ι → RatFunc ℚ) :
    ∃ (D : ℤ[X]) (a : ι → ℤ[X]),
      D ≠ 0 ∧ ∀ i, intPolyToRatFunc D * f i = intPolyToRatFunc (a i) := by
  classical
  haveI := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ d a : ℤ[X], d ≠ 0 ∧ intPolyToRatFunc d * f i = intPolyToRatFunc a :=
    fun i => exists_intPoly_mul_eq (f i)
  choose d b hd hb using hex
  let D : ℤ[X] := ∏ i : ι, d i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  let a : ι → ℤ[X] := fun i => (∏ j ∈ Finset.univ.erase i, d j) * b i
  refine ⟨D, a, hD_ne, fun i => ?_⟩
  have hD_eq : D = (∏ j ∈ Finset.univ.erase i, d j) * d i :=
    (Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)).symm
  rw [hD_eq, map_mul, mul_assoc, hb i, ← map_mul]

private theorem degree_sum_monomial_lt {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R) :
    (∑ k : Fin n, Polynomial.monomial k.1 (f k)).degree < (n : WithBot ℕ) := by
  induction Finset.univ (α := Fin n) using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_monomial_le a.1 _).trans_lt (WithBot.coe_lt_coe.mpr a.2)) ih)

/-- Scaling a monic polynomial `P₀ ∈ (RatFunc ℚ)[X]` by a nonzero `c ∈ ℤ[T]` yields a monic
polynomial `P ∈ ℤ[T][X]` whose `RatFunc ℚ`-image vanishes at `c * θ`. -/
theorem exists_monic_intPoly_scale {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    {θ : L} (hθ : IsIntegral (RatFunc ℚ) θ) :
    ∃ (c : ℤ[X]) (P : ℤ[X][X]),
      c ≠ 0 ∧ P.Monic ∧ P.natDegree = (minpoly (RatFunc ℚ) θ).natDegree ∧
      Polynomial.aeval (algebraMap (RatFunc ℚ) L (intPolyToRatFunc c) * θ)
        (toRatFuncPoly P) = 0 := by
  let P₀ : (RatFunc ℚ)[X] := minpoly (RatFunc ℚ) θ
  let n : ℕ := P₀.natDegree
  have hP₀_monic : P₀.Monic := minpoly.monic hθ
  obtain ⟨c, a, hc_ne, hca⟩ :=
    exists_common_denom_intPoly (fun k : Fin n => P₀.coeff k.1)
  let P : ℤ[X][X] :=
    X ^ n + ∑ k : Fin n, Polynomial.monomial k.1 (c ^ (n - 1 - k.1) * a k)
  have hsum_deg : (∑ k : Fin n, Polynomial.monomial k.1 (c ^ (n - 1 - k.1) * a k)).degree <
      (n : WithBot ℕ) :=
    degree_sum_monomial_lt (fun k : Fin n => c ^ (n - 1 - k.1) * a k)
  have hP_monic : P.Monic := by
    apply Polynomial.monic_X_pow_add
    exact hsum_deg
  have hP_deg : P.natDegree = n := by
    have hdeg : P.degree = (n : WithBot ℕ) := by
      dsimp only [P]
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow n
      · rw [Polynomial.degree_X_pow]; exact hsum_deg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  refine ⟨c, P, hc_ne, hP_monic, hP_deg, ?_⟩
  let cF : RatFunc ℚ := intPolyToRatFunc c
  let cL : L := algebraMap (RatFunc ℚ) L cF
  have hcoeff_eq : ∀ k : Fin n,
      intPolyToRatFunc (c ^ (n - 1 - k.1) * a k) = cF ^ (n - k.1) * P₀.coeff k.1 := by
    intro k
    rw [map_mul, map_pow, ← hca k, ← mul_assoc, ← pow_succ]
    congr 2
    omega
  have hP_eval : Polynomial.aeval (cL * θ) (toRatFuncPoly P) =
      cL ^ n * Polynomial.aeval θ P₀ := by
    have hP₀_eq : P₀ = X ^ n + ∑ k : Fin n, Polynomial.monomial k.1 (P₀.coeff k.1) := by
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
      by_cases hk : k < n
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), zero_add]
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
        · rw [Polynomial.coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · intro b _ hb
          have hne : b.1 ≠ k := fun h => hb (Fin.ext h)
          rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hne)]
        · intro h; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) h
      · by_cases hkn : k = n
        · subst hkn
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Finset.sum_eq_zero, add_zero]
          · exact hP₀_monic.coeff_natDegree
          · intro b _
            rw [Polynomial.coeff_monomial,
              ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt b.2))]
        · have hgt : n < k := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hkn), Finset.sum_eq_zero, add_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
          · intro b _
            rw [Polynomial.coeff_monomial,
              ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt (lt_trans b.2 hgt)))]
    have hmapP : toRatFuncPoly P =
        X ^ n + ∑ k : Fin n, Polynomial.monomial k.1 (cF ^ (n - k.1) * P₀.coeff k.1) := by
      dsimp only [toRatFuncPoly, P]
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.map_monomial, hcoeff_eq k]
    rw [hmapP, map_add, map_pow, Polynomial.aeval_X, map_sum, mul_pow]
    conv_rhs => rw [hP₀_eq]
    rw [map_add, map_pow, Polynomial.aeval_X, map_sum, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow, mul_pow]
    have hpow : cL ^ (n - k.1) * cL ^ k.1 = cL ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt k.2)]
    calc cL ^ (n - k.1) * algebraMap (RatFunc ℚ) L (P₀.coeff k.1) * (cL ^ k.1 * θ ^ k.1)
        = (cL ^ (n - k.1) * cL ^ k.1) * (algebraMap (RatFunc ℚ) L (P₀.coeff k.1) * θ ^ k.1) := by
          ring
      _ = cL ^ n * (algebraMap (RatFunc ℚ) L (P₀.coeff k.1) * θ ^ k.1) := by rw [hpow]
  rw [hP_eval, minpoly.aeval, mul_zero]

/-! ## Section 2: Milestone 1 — Clean algebraic specialization bridge -/

/-- If `P ∈ ℤ[T][X]` is monic with `toRatFuncPoly P = minpoly (RatFunc ℚ) θ`, and `Q ∈ ℤ[T][X]`
vanishes at `θ`, then `P ∣ Q` already in `ℤ[T][X]`. -/
theorem dvd_of_aeval_toRatFuncPoly_eq_zero {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    {θ : L} {P Q : ℤ[X][X]} (hP : P.Monic) (hmin : toRatFuncPoly P = minpoly (RatFunc ℚ) θ)
    (hQ : Polynomial.aeval θ (toRatFuncPoly Q) = 0) : P ∣ Q := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hP]
  by_contra hR
  set R : ℤ[X][X] := Q %ₘ P
  have hdecomp : R + P * (Q /ₘ P) = Q := Polynomial.modByMonic_add_div Q P
  have hR_eval : Polynomial.aeval θ (toRatFuncPoly R) = 0 := by
    have hmap : toRatFuncPoly R + toRatFuncPoly P * toRatFuncPoly (Q /ₘ P) = toRatFuncPoly Q := by
      unfold toRatFuncPoly
      rw [← Polynomial.map_mul, ← Polynomial.map_add, hdecomp]
    have hae := congrArg (Polynomial.aeval θ) hmap
    rw [map_add, map_mul, hmin, minpoly.aeval, zero_mul, add_zero, hQ] at hae
    exact hae
  have hdvd : toRatFuncPoly P ∣ toRatFuncPoly R := by
    rw [hmin]
    exact minpoly.dvd (RatFunc ℚ) θ hR_eval
  have hR_ne : toRatFuncPoly R ≠ 0 := by
    intro h0
    exact hR (toRatFuncPoly_injective (by rw [h0]; exact (Polynomial.map_zero intPolyToRatFunc).symm))
  have hdeg_le : (toRatFuncPoly P).degree ≤ (toRatFuncPoly R).degree :=
    Polynomial.degree_le_of_dvd hdvd hR_ne
  have hdeg_R : (toRatFuncPoly R).degree = R.degree :=
    Polynomial.degree_map_eq_of_injective intPolyToRatFunc_injective R
  have hdeg_P : (toRatFuncPoly P).degree = P.degree :=
    Polynomial.degree_map_eq_of_injective intPolyToRatFunc_injective P
  have hdeg_lt : R.degree < P.degree := by
    by_cases hP1 : P = 1
    · exfalso; exact hR (by change Q %ₘ P = 0; rw [hP1]; exact Polynomial.modByMonic_one Q)
    · exact Polynomial.degree_modByMonic_lt Q hP
  rw [hdeg_P, hdeg_R] at hdeg_le
  exact not_lt_of_ge hdeg_le hdeg_lt

/-- Denominator-cleared substitution of `A(T, X) / D(T)` into `F(T, X)` of degree `≤ n`:
`homogEval F D A n = ∑ k ≤ n, C(F_k(T) * D(T)^{n - k}) * A(T, X)^k ∈ ℤ[T][X]`. -/
noncomputable def homogEval (F : ℤ[X][X]) (D : ℤ[X]) (A : ℤ[X][X]) (n : ℕ) : ℤ[X][X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (F.coeff k * D ^ (n - k)) * A ^ k

/-- Universal evaluation identity for `homogEval` over any field `K` along `φ : ℤ[T] →+* K`. -/
theorem eval₂_homogEval {K : Type*} [Field K] (φ : ℤ[X] →+* K) (x : K)
    {F : ℤ[X][X]} {D : ℤ[X]} {A : ℤ[X][X]} {n : ℕ} (hdeg : F.natDegree ≤ n) (hD : φ D ≠ 0) :
    (homogEval F D A n).eval₂ φ x =
      (φ D) ^ n * F.eval₂ φ (A.eval₂ φ x / φ D) := by
  unfold homogEval
  rw [Polynomial.eval₂_finsetSum]
  rw [Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_mul, map_pow, div_pow]
  have hpow : (φ D) ^ (n - k) * (φ D) ^ k = (φ D) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  have hdk : (φ D) ^ k ≠ 0 := pow_ne_zero k hD
  field_simp [hdk]
  rw [← hpow]
  ring

/-- **Explicit algebraic specialization theorem (Milestone 1 core).**
Given a monic polynomial `P(T, X) ∈ ℤ[T][X]` of degree `n = |G|`, a denominator `D(T) ∈ ℤ[T]`,
and action polynomials `A_σ(T, X) ∈ ℤ[T][X]` (of `X`-degree `≤ n`) satisfying the algebraic
divisibility identities modulo `P` in `ℤ[T][X]`, any specialization `t₀ ∈ ℤ` where `D(t₀) ≠ 0`,
`P(t₀, X)` is irreducible over `ℚ`, and the specialized polynomials `A_σ(t₀, X)` are pairwise
distinct modulo `P(t₀, X)` (e.g., distinct of degree `< n`) produces a `GaloisRealization ℚ G`
with field `AdjoinRoot (specializeRat P t₀)`. -/
noncomputable def galoisRealizationOfSpecialization {G : Type v} [Group G] [Finite G]
    (P : ℤ[X][X]) (D : ℤ[X]) (A : G → ℤ[X][X])
    (hP_monic : P.Monic) (hP_deg : P.natDegree = Nat.card G)
    (hA_deg : ∀ σ, (A σ).natDegree ≤ P.natDegree)
    (hroot : ∀ σ, P ∣ homogEval P D (A σ) P.natDegree)
    (hone : P ∣ A 1 - Polynomial.C D * X)
    (hmul : ∀ σ τ, P ∣ homogEval (A τ) D (A σ) P.natDegree -
      Polynomial.C (D ^ P.natDegree) * A (σ * τ))
    (t₀ : ℤ) (hD₀ : D.eval t₀ ≠ 0)
    (hirr : Irreducible (specializeRat P t₀))
    (hdist : ∀ σ τ : G, σ ≠ τ →
      (specializeRat (A σ) t₀).eval₂ (AdjoinRoot.of (specializeRat P t₀))
        (AdjoinRoot.root (specializeRat P t₀)) ≠
      (specializeRat (A τ) t₀).eval₂ (AdjoinRoot.of (specializeRat P t₀))
        (AdjoinRoot.root (specializeRat P t₀))) :
    GaloisRealization ℚ G := by
  classical
  haveI : Fact (Irreducible (specializeRat P t₀)) := ⟨hirr⟩
  let P₀ : ℚ[X] := specializeRat P t₀
  let K := AdjoinRoot P₀
  let α : K := AdjoinRoot.root P₀
  let ψ : ℤ[X] →+* K := (AdjoinRoot.of P₀).comp (evalIntToRat t₀)
  have hP₀_monic : P₀.Monic := specializeRat_monic hP_monic t₀
  have hP₀_deg : P₀.natDegree = Nat.card G := by
    rw [specializeRat_natDegree hP_monic t₀, hP_deg]
  have hP₀_ne : P₀ ≠ 0 := hP₀_monic.ne_zero
  have hψD_ne : ψ D ≠ 0 := by
    change AdjoinRoot.of P₀ ((D.eval t₀ : ℤ) : ℚ) ≠ 0
    have hq : ((D.eval t₀ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD₀
    exact (map_ne_zero_iff (AdjoinRoot.of P₀) (RingHom.injective (AdjoinRoot.of P₀))).mpr hq
  have heval_spec : ∀ F : ℤ[X][X],
      F.eval₂ ψ α = (specializeRat F t₀).eval₂ (AdjoinRoot.of P₀) α := fun F => by
    change F.eval₂ ((AdjoinRoot.of P₀).comp (evalIntToRat t₀)) α =
      (F.map (evalIntToRat t₀)).eval₂ (AdjoinRoot.of P₀) α
    rw [Polynomial.eval₂_map]
  have hP_zero : P.eval₂ ψ α = 0 := by
    rw [heval_spec]
    exact AdjoinRoot.eval₂_root P₀
  have hdvd_zero : ∀ Q : ℤ[X][X], P ∣ Q → Q.eval₂ ψ α = 0 := by
    rintro Q ⟨W, rfl⟩
    rw [Polynomial.eval₂_mul, hP_zero, zero_mul]
  -- Specialized images `α_σ = A_σ(t₀, α) / D(t₀)` in `K`.
  let rootImg : G → K := fun σ => (A σ).eval₂ ψ α / ψ D
  have hrootImg_root : ∀ σ : G, P₀.eval₂ (AdjoinRoot.of P₀) (rootImg σ) = 0 := by
    intro σ
    have h0 := hdvd_zero _ (hroot σ)
    rw [eval₂_homogEval ψ α (le_refl P.natDegree) hψD_ne] at h0
    have hPeval : P.eval₂ ψ (rootImg σ) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hψD_ne)
    change (P.map (evalIntToRat t₀)).eval₂ (AdjoinRoot.of P₀) (rootImg σ) = 0
    rw [Polynomial.eval₂_map]
    exact hPeval
  have hrootImg_inj : Function.Injective rootImg := by
    intro σ τ hst
    by_contra hne
    have hnum : (A σ).eval₂ ψ α = (A τ).eval₂ ψ α := by
      have := congrArg (· * ψ D) hst
      simpa only [rootImg, div_mul_cancel₀ _ hψD_ne] using this
    rw [heval_spec, heval_spec] at hnum
    exact hdist σ τ hne hnum
  -- Finite-dimensionality of `K / ℚ` and degree `= |G|`.
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hP₀_ne
  haveI : FiniteDimensional ℚ K := pb.finite
  have hfinrank : Module.finrank ℚ K = Nat.card G := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hP₀_deg]
  -- `P₀` splits completely in `K` into `∏ σ, (X - C (rootImg σ))`, so `K` is a splitting field!
  haveI : Fintype G := Fintype.ofFinite G
  have hprod_dvd : (∏ σ : G, (X - Polynomial.C (rootImg σ))) ∣ P₀.map (algebraMap ℚ K) := by
    apply Finset.prod_dvd_of_coprime
    · intro σ _ τ _ hne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hrootImg_inj.ne hne)))
    · intro σ _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
      exact hrootImg_root σ
  have hprod_monic : (∏ σ : G, (X - Polynomial.C (rootImg σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (rootImg σ)
  have hprod_deg : (∏ σ : G, (X - Polynomial.C (rootImg σ))).natDegree = Nat.card G := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (rootImg σ)]
    simp [Nat.card_eq_fintype_card]
  have hP₀_fac : P₀.map (algebraMap ℚ K) = ∏ σ : G, (X - Polynomial.C (rootImg σ)) := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hprod_monic (hP₀_monic.map (algebraMap ℚ K)) hprod_dvd
    rw [hP₀_monic.natDegree_map, hP₀_deg, hprod_deg]
  have hsplits : (P₀.map (algebraMap ℚ K)).Splits := by
    rw [hP₀_fac]
    exact Polynomial.Splits.prod fun σ _ => Polynomial.Splits.X_sub_C (rootImg σ)
  have hadjoin : Algebra.adjoin ℚ (P₀.rootSet K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hα_mem : α ∈ P₀.rootSet K :=
      (Polynomial.mem_rootSet_of_ne hP₀_ne).mpr (by
        rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root P₀)
    have hsub : Algebra.adjoin ℚ {α} ≤ Algebra.adjoin ℚ (P₀.rootSet K) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_mem)
    apply hsub
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hmk : AdjoinRoot.mk P₀ q = Polynomial.aeval α q := by
        have hEq : (algebraMap ℚ K) = AdjoinRoot.of P₀ := Subsingleton.elim _ _
        rw [Polynomial.aeval_def, hEq, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
        rfl
      rw [hmk]
      exact Polynomial.aeval_mem_adjoin_singleton ℚ α
  haveI : P₀.IsSplittingField ℚ K := ⟨hsplits, hadjoin⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hirr.separable
  -- Build the group homomorphism `φ : G →* (K ≃ₐ[ℚ] K)` sending `α ↦ rootImg σ`.
  let endom : G → (K →ₐ[ℚ] K) := fun σ =>
    AdjoinRoot.liftAlgHom P₀ (Algebra.ofId ℚ K) (rootImg σ) (hrootImg_root σ)
  have hendom_root : ∀ σ : G, endom σ α = rootImg σ := fun σ => by
    change AdjoinRoot.lift (AdjoinRoot.of P₀) (rootImg σ) (hrootImg_root σ) (AdjoinRoot.root P₀) =
      rootImg σ
    exact AdjoinRoot.lift_root (hrootImg_root σ)
  let aut : G → (K ≃ₐ[ℚ] K) := fun σ =>
    AlgEquiv.ofBijective (endom σ)
      ⟨(endom σ).injective,
        (LinearMap.injective_iff_surjective (f := (endom σ).toLinearMap)).mp (endom σ).injective⟩
  have haut_root : ∀ σ : G, aut σ α = rootImg σ := hendom_root
  have hpb_gen : pb.gen = α := rfl
  have haut_one : aut 1 = 1 := by
    apply AlgEquiv.ext
    intro x
    change endom 1 x = x
    have h1 : endom 1 = AlgHom.id ℚ K := by
      apply pb.algHom_ext
      rw [hpb_gen, hendom_root 1, AlgHom.id_apply]
      have h0 := hdvd_zero _ hone
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X] at h0
      have hA1 : (A 1).eval₂ ψ α = ψ D * α := sub_eq_zero.mp h0
      dsimp only [rootImg]
      rw [hA1, mul_div_cancel_left₀ _ hψD_ne]
    exact congrArg (fun f => f x) h1
  have haut_mul : ∀ σ τ : G, aut (σ * τ) = aut σ * aut τ := by
    intro σ τ
    apply AlgEquiv.ext
    intro x
    change endom (σ * τ) x = endom σ (endom τ x)
    have heq : endom (σ * τ) = (endom σ).comp (endom τ) := by
      apply pb.algHom_ext
      rw [hpb_gen, AlgHom.comp_apply, hendom_root (σ * τ), hendom_root τ]
      -- Compute `endom σ (rootImg τ) = A_τ(t₀, rootImg σ) / ψ D`.
      have hcomp_ψ : (endom σ).toRingHom.comp ψ = ψ :=
        RingHom.ext fun p => (endom σ).commutes (evalIntToRat t₀ p)
      have happly_rootImg : endom σ (rootImg τ) = (A τ).eval₂ ψ (rootImg σ) / ψ D := by
        dsimp only [rootImg]
        rw [map_div₀]
        congr 1
        · change (endom σ).toRingHom ((A τ).eval₂ ψ α) = (A τ).eval₂ ψ (rootImg σ)
          rw [Polynomial.hom_eval₂ (A τ) ψ (endom σ).toRingHom α, hcomp_ψ]
          exact congrArg ((A τ).eval₂ ψ) (hendom_root σ)
        · exact (endom σ).commutes (evalIntToRat t₀ D)
      rw [happly_rootImg]
      have h0 := hdvd_zero _ (hmul σ τ)
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow,
        eval₂_homogEval ψ α (hA_deg τ) hψD_ne] at h0
      have hnum : (ψ D) ^ P.natDegree * (A τ).eval₂ ψ (rootImg σ) =
          (ψ D) ^ P.natDegree * (A (σ * τ)).eval₂ ψ α := sub_eq_zero.mp h0
      have hcancel := mul_left_cancel₀ (pow_ne_zero P.natDegree hψD_ne) hnum
      dsimp only [rootImg]
      rw [hcancel]
    exact congrArg (fun f => f x) heq
  let φ : G →* (K ≃ₐ[ℚ] K) :=
    { toFun := aut
      map_one' := haut_one
      map_mul' := haut_mul }
  have hφ_inj : Function.Injective φ := by
    intro σ τ hst
    apply hrootImg_inj
    rw [← haut_root σ, ← haut_root τ]
    exact congrArg (fun f => f α) hst
  have hcard : Nat.card G = Nat.card (K ≃ₐ[ℚ] K) := by
    rw [IsGalois.card_aut_eq_finrank, hfinrank]
  have hφ_bij : Function.Bijective φ :=
    (Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
  exact
    { L := K
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := inferInstance
      iso := MulEquiv.ofBijective φ hφ_bij }

/-- **Milestone 1 (Algebraic Specialization Bridge, generator-preserving form).**
Every Galois realization of a finite group `G` over `RatFunc ℚ` admits a primitive element `θ`,
a monic polynomial `P(T, X) ∈ ℤ[T][X]` of degree `|G|` whose `RatFunc ℚ`-image is
`minpoly (RatFunc ℚ) θ` (hence irreducible over `ℚ(T)`), and a nonzero exclusion polynomial
`E(T) ∈ ℤ[T]` such that for every `t₀ ∈ ℤ` with `E(t₀) ≠ 0` and `specializeRat P t₀` irreducible
over `ℚ`, the stem field `AdjoinRoot (specializeRat P t₀)` is Galois over `ℚ` with Galois group
isomorphic to `G`. -/
theorem exists_specialization_model_adjoinRoot {G : Type v} [Group G] [Finite G]
    (r : GaloisRealization (RatFunc ℚ) G) :
    letI := r.to_field
    letI := r.to_algebra
    ∃ (θ : r.L) (P : ℤ[X][X]) (E : ℤ[X]),
      (RatFunc ℚ)⟮θ⟯ = ⊤ ∧ toRatFuncPoly P = minpoly (RatFunc ℚ) θ ∧
      P.Monic ∧ P.natDegree = Nat.card G ∧ Irreducible (toRatFuncPoly P) ∧ E ≠ 0 ∧
      ∀ (t₀ : ℤ), E.eval t₀ ≠ 0 → ∀ (hirr : Irreducible (specializeRat P t₀)),
        haveI : Fact (Irreducible (specializeRat P t₀)) := ⟨hirr⟩
        IsGalois ℚ (AdjoinRoot (specializeRat P t₀)) ∧
        Nonempty (G ≃* (AdjoinRoot (specializeRat P t₀) ≃ₐ[ℚ] AdjoinRoot (specializeRat P t₀))) := by
  classical
  letI : Field r.L := r.to_field
  letI : Algebra (RatFunc ℚ) r.L := r.to_algebra
  letI : IsGalois (RatFunc ℚ) r.L := r.to_isGalois
  haveI : FiniteDimensional (RatFunc ℚ) r.L := finiteDimensional_of_realization r.iso
  haveI : Fintype G := Fintype.ofFinite G
  have hfin : Module.finrank (RatFunc ℚ) r.L = Nat.card G := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr r.iso.toEquiv).symm
  -- Choose a primitive element `θ₀` of `r.L / RatFunc ℚ` and scale it to be integral over `ℤ[T]`.
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element (RatFunc ℚ) r.L
  have hθ₀_int : IsIntegral (RatFunc ℚ) θ₀ := Algebra.IsIntegral.isIntegral θ₀
  obtain ⟨c, P, hc_ne, hP_monic, hP_deg_eq, hP_zero⟩ := exists_monic_intPoly_scale hθ₀_int
  let cF : RatFunc ℚ := intPolyToRatFunc c
  have hcF_ne : cF ≠ 0 := by
    intro h0
    exact hc_ne (intPolyToRatFunc_injective (by change cF = intPolyToRatFunc 0; rw [h0, map_zero]))
  let θ : r.L := algebraMap (RatFunc ℚ) r.L cF * θ₀
  have hθ_gen : (RatFunc ℚ)⟮θ⟯ = ⊤ := by
    have hmul := IntermediateField.adjoin_simple_mul_algebraMap (F := RatFunc ℚ) θ₀ cF hcF_ne
    rw [mul_comm] at hmul
    change (RatFunc ℚ)⟮algebraMap (RatFunc ℚ) r.L cF * θ₀⟯ = ⊤
    rw [hmul, hθ₀]
  have hθ_int : IsIntegral (RatFunc ℚ) θ := Algebra.IsIntegral.isIntegral θ
  have hmin_deg : (minpoly (RatFunc ℚ) θ).natDegree = Nat.card G := by
    rw [← IntermediateField.adjoin.finrank hθ_int, hθ_gen, IntermediateField.finrank_top', hfin]
  have hθ₀_deg : (minpoly (RatFunc ℚ) θ₀).natDegree = Nat.card G := by
    rw [← IntermediateField.adjoin.finrank hθ₀_int, hθ₀, IntermediateField.finrank_top', hfin]
  have hP_deg : P.natDegree = Nat.card G := by rw [hP_deg_eq, hθ₀_deg]
  have hmin_eq : toRatFuncPoly P = minpoly (RatFunc ℚ) θ := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hθ_int) (toRatFuncPoly_monic hP_monic)
      (minpoly.dvd (RatFunc ℚ) θ hP_zero)
    rw [toRatFuncPoly_natDegree hP_monic, hP_deg, hmin_deg]
  have hP_irr : Irreducible (toRatFuncPoly P) := by
    rw [hmin_eq]
    exact minpoly.irreducible hθ_int
  -- Express every Galois conjugate `r.iso σ θ` in the power basis `1, θ, …, θ^{n-1}`.
  let pbSub : PowerBasis (RatFunc ℚ) (RatFunc ℚ)⟮θ⟯ := IntermediateField.adjoin.powerBasis hθ_int
  let eTop : (RatFunc ℚ)⟮θ⟯ ≃ₐ[RatFunc ℚ] r.L :=
    (IntermediateField.equivOfEq hθ_gen).trans IntermediateField.topEquiv
  let pb : PowerBasis (RatFunc ℚ) r.L := pbSub.map eTop
  have hpb_gen : pb.gen = θ := rfl
  have hpb_dim : pb.dim = P.natDegree := by
    change (minpoly (RatFunc ℚ) θ).natDegree = P.natDegree
    rw [hmin_deg, hP_deg]
  let coeffs : G × Fin pb.dim → RatFunc ℚ := fun p => pb.basis.repr (r.iso p.1 θ) p.2
  obtain ⟨D, a, hD_ne, hDa⟩ := exists_common_denom_intPoly coeffs
  let A : G → ℤ[X][X] := fun σ => ∑ j : Fin pb.dim, Polynomial.monomial j.1 (a (σ, j))
  have hA_deg_lt : ∀ σ : G, (A σ).degree < (P.natDegree : WithBot ℕ) := fun σ => by
    rw [← hpb_dim]
    exact degree_sum_monomial_lt (fun j : Fin pb.dim => a (σ, j))
  have hA_deg : ∀ σ : G, (A σ).natDegree ≤ P.natDegree := fun σ => by
    by_cases h0 : A σ = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · exact le_of_lt ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hA_deg_lt σ))
  -- Key identity in `r.L`: `A_σ(T, θ) = D(T) * (r.iso σ θ)`.
  let φL : ℤ[X] →+* r.L := (algebraMap (RatFunc ℚ) r.L).comp intPolyToRatFunc
  have hφL_eval : ∀ (x : r.L) (Q : ℤ[X][X]),
      Q.eval₂ φL x = Polynomial.aeval x (toRatFuncPoly Q) := fun x Q => by
    rw [Polynomial.aeval_def, toRatFuncPoly, Polynomial.eval₂_map]
  have hA_eval : ∀ σ : G, (A σ).eval₂ φL θ = φL D * r.iso σ θ := by
    intro σ
    have hrepr := pb.basis.sum_repr (r.iso σ θ)
    dsimp only [A]
    rw [Polynomial.eval₂_finsetSum]
    conv_rhs => rw [← hrepr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.eval₂_monomial]
    change algebraMap (RatFunc ℚ) r.L (intPolyToRatFunc (a (σ, j))) * θ ^ j.1 =
      algebraMap (RatFunc ℚ) r.L (intPolyToRatFunc D) * (coeffs (σ, j) • pb.basis j)
    rw [← hDa (σ, j), map_mul, Algebra.smul_def, pb.basis_eq_pow, hpb_gen, mul_assoc]
  have hφLD_ne : φL D ≠ 0 := by
    have hDF : intPolyToRatFunc D ≠ 0 := fun h0 =>
      hD_ne (intPolyToRatFunc_injective (by rw [h0, map_zero]))
    exact (map_ne_zero_iff (algebraMap (RatFunc ℚ) r.L)
      (RingHom.injective (algebraMap (RatFunc ℚ) r.L))).mpr hDF
  -- Divisibility identities in `ℤ[T][X]`:
  have hroot : ∀ σ : G, P ∣ homogEval P D (A σ) P.natDegree := by
    intro σ
    apply dvd_of_aeval_toRatFuncPoly_eq_zero hP_monic hmin_eq
    rw [← hφL_eval θ, eval₂_homogEval φL θ (le_refl _) hφLD_ne, hA_eval σ,
      mul_div_cancel_left₀ _ hφLD_ne, hφL_eval (r.iso σ θ)]
    have hconj : Polynomial.aeval (r.iso σ θ) (toRatFuncPoly P) = 0 := by
      change Polynomial.aeval ((r.iso σ).toAlgHom θ) (toRatFuncPoly P) = 0
      rw [Polynomial.aeval_algHom_apply (r.iso σ).toAlgHom θ (toRatFuncPoly P), hmin_eq,
        minpoly.aeval, map_zero]
    rw [hconj, mul_zero]
  have hone : P ∣ A 1 - Polynomial.C D * X := by
    apply dvd_of_aeval_toRatFuncPoly_eq_zero hP_monic hmin_eq
    rw [← hφL_eval θ, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, hA_eval 1, map_one, AlgEquiv.one_apply, sub_self]
  have hmul : ∀ σ τ : G, P ∣ homogEval (A τ) D (A σ) P.natDegree -
      Polynomial.C (D ^ P.natDegree) * A (σ * τ) := by
    intro σ τ
    apply dvd_of_aeval_toRatFuncPoly_eq_zero hP_monic hmin_eq
    rw [← hφL_eval θ, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow,
      eval₂_homogEval φL θ (hA_deg τ) hφLD_ne, hA_eval σ, mul_div_cancel_left₀ _ hφLD_ne,
      hA_eval (σ * τ)]
    have hstep : (A τ).eval₂ φL (r.iso σ θ) = φL D * r.iso (σ * τ) θ := by
      have hcomm : (r.iso σ).toRingHom.comp φL = φL :=
        RingHom.ext fun p => (r.iso σ).commutes (intPolyToRatFunc p)
      calc (A τ).eval₂ φL (r.iso σ θ)
          = (A τ).eval₂ ((r.iso σ).toRingHom.comp φL) (r.iso σ θ) := by rw [hcomm]
        _ = r.iso σ ((A τ).eval₂ φL θ) := (Polynomial.hom_eval₂ (A τ) φL (r.iso σ).toRingHom θ).symm
        _ = r.iso σ (φL D * r.iso τ θ) := by rw [hA_eval τ]
        _ = r.iso σ (φL D) * r.iso σ (r.iso τ θ) := map_mul _ _ _
        _ = φL D * r.iso (σ * τ) θ := by
            have hfix : r.iso σ (φL D) = φL D := (r.iso σ).commutes (intPolyToRatFunc D)
            have hcomp : r.iso σ (r.iso τ θ) = r.iso (σ * τ) θ := by
              rw [map_mul r.iso σ τ]; rfl
            rw [hfix, hcomp]
    rw [hstep, sub_self]
  -- Pairwise distinctness of `A_σ` and `A_τ` for `σ ≠ τ` yields nonzero difference coefficients.
  have hdiff_exists : ∀ p : {p : G × G // p.1 ≠ p.2},
      ∃ j : Fin pb.dim, a (p.1.1, j) - a (p.1.2, j) ≠ 0 := by
    rintro ⟨⟨σ, τ⟩, hne⟩
    by_contra hall
    push Not at hall
    have hAeq : A σ = A τ := by
      dsimp only [A]
      apply Finset.sum_congr rfl
      intro j _
      rw [sub_eq_zero.mp (hall j)]
    have heq_img : r.iso σ θ = r.iso τ θ := by
      apply mul_left_cancel₀ hφLD_ne
      rw [← hA_eval σ, ← hA_eval τ, hAeq]
    have heq_iso : r.iso σ = r.iso τ := by
      have hhom : (r.iso σ).toAlgHom = (r.iso τ).toAlgHom := pb.algHom_ext heq_img
      exact AlgEquiv.ext fun x => congrArg (fun f => f x) hhom
    exact hne (r.iso.injective heq_iso)
  choose jdiff hjdiff using hdiff_exists
  let E : ℤ[X] := D * ∏ p : {p : G × G // p.1 ≠ p.2}, (a (p.1.1, jdiff p) - a (p.1.2, jdiff p))
  have hE_ne : E ≠ 0 :=
    mul_ne_zero hD_ne (Finset.prod_ne_zero_iff.mpr fun p _ => hjdiff p)
  refine ⟨θ, P, E, hθ_gen, hmin_eq, hP_monic, hP_deg, hP_irr, hE_ne, ?_⟩
  intro t₀ hE₀ hirr
  have hE₀_split : D.eval t₀ ≠ 0 ∧
      ∀ p : {p : G × G // p.1 ≠ p.2},
        (a (p.1.1, jdiff p) - a (p.1.2, jdiff p)).eval t₀ ≠ 0 := by
    dsimp only [E] at hE₀
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at hE₀
    exact ⟨left_ne_zero_of_mul hE₀,
      fun p => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hE₀) p (Finset.mem_univ p)⟩
  have hdist : ∀ σ τ : G, σ ≠ τ →
      (specializeRat (A σ) t₀).eval₂ (AdjoinRoot.of (specializeRat P t₀))
        (AdjoinRoot.root (specializeRat P t₀)) ≠
      (specializeRat (A τ) t₀).eval₂ (AdjoinRoot.of (specializeRat P t₀))
        (AdjoinRoot.root (specializeRat P t₀)) := by
    intro σ τ hne hval_eq
    let P₀ := specializeRat P t₀
    have hP₀_monic : P₀.Monic := specializeRat_monic hP_monic t₀
    have hdiff_ne : specializeRat (A σ - A τ) t₀ ≠ 0 := by
      intro h0
      let p : {p : G × G // p.1 ≠ p.2} := ⟨(σ, τ), hne⟩
      have hc0 : (specializeRat (A σ - A τ) t₀).coeff (jdiff p).1 = 0 := by rw [h0]; simp
      have hcoeff_A : ∀ ρ : G, (A ρ).coeff (jdiff p).1 = a (ρ, jdiff p) := fun ρ => by
        dsimp only [A]
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (jdiff p)]
        · rw [Polynomial.coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · intro b _ hb
          have hne' : b.1 ≠ (jdiff p).1 := fun h => hb (Fin.ext h)
          rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hne')]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [specializeRat, Polynomial.coeff_map, Polynomial.coeff_sub, hcoeff_A σ, hcoeff_A τ,
        evalIntToRat_apply] at hc0
      exact hE₀_split.2 p (Int.cast_injective hc0)
    have hdiff_deg : (specializeRat (A σ - A τ) t₀).degree < P₀.degree := by
      have hlt : (A σ - A τ).degree < P.degree := by
        have hP_eq : P.degree = (P.natDegree : WithBot ℕ) :=
          Polynomial.degree_eq_natDegree hP_monic.ne_zero
        rw [hP_eq]
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt (hA_deg_lt σ) (hA_deg_lt τ))
      have hP₀_eq : P₀.degree = P.degree := by
        rw [Polynomial.degree_eq_natDegree hP₀_monic.ne_zero,
          Polynomial.degree_eq_natDegree hP_monic.ne_zero, specializeRat_natDegree hP_monic t₀]
      rw [hP₀_eq]
      exact (Polynomial.degree_map_le).trans_lt hlt
    have hdiff_zero :
        (specializeRat (A σ - A τ) t₀).eval₂ (AdjoinRoot.of P₀) (AdjoinRoot.root P₀) = 0 := by
      rw [specializeRat, Polynomial.map_sub, Polynomial.eval₂_sub]
      exact sub_eq_zero.mpr hval_eq
    haveI : Fact (Irreducible P₀) := ⟨hirr⟩
    have hmk0 : AdjoinRoot.mk P₀ (specializeRat (A σ - A τ) t₀) = 0 := by
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
      exact hdiff_zero
    exact AdjoinRoot.mk_ne_zero_of_degree_lt hP₀_monic hdiff_ne hdiff_deg hmk0
  let rspec := galoisRealizationOfSpecialization P D A hP_monic hP_deg hA_deg hroot hone hmul t₀
    hE₀_split.1 hirr hdist
  haveI : Fact (Irreducible (specializeRat P t₀)) := ⟨hirr⟩
  exact ⟨rspec.to_isGalois, ⟨rspec.iso⟩⟩

/-- **Milestone 1 (Algebraic Specialization Bridge).**
Every Galois realization of a finite group `G` over `RatFunc ℚ` admits a monic polynomial
`P(T, X) ∈ ℤ[T][X]` of degree `|G|` irreducible over `ℚ(T)` and a nonzero exclusion polynomial
`E(T) ∈ ℤ[T]` such that every `t₀ ∈ ℤ` with `E(t₀) ≠ 0` and `specializeRat P t₀` irreducible
over `ℚ` yields a `GaloisRealization ℚ G`. -/
theorem exists_specialization_model {G : Type v} [Group G] [Finite G]
    (r : GaloisRealization (RatFunc ℚ) G) :
    ∃ (P : ℤ[X][X]) (E : ℤ[X]),
      P.Monic ∧ P.natDegree = Nat.card G ∧ Irreducible (toRatFuncPoly P) ∧ E ≠ 0 ∧
      ∀ (t₀ : ℤ), E.eval t₀ ≠ 0 → Irreducible (specializeRat P t₀) →
        Nonempty (GaloisRealization ℚ G) := by
  obtain ⟨_, P, E, _, _, hPm, hPd, hPi, hEn, hspec⟩ := exists_specialization_model_adjoinRoot r
  refine ⟨P, E, hPm, hPd, hPi, hEn, fun t₀ hE₀ hirr => ?_⟩
  haveI : Fact (Irreducible (specializeRat P t₀)) := ⟨hirr⟩
  obtain ⟨hGal, ⟨iso⟩⟩ := hspec t₀ hE₀ hirr
  exact ⟨{ L := AdjoinRoot (specializeRat P t₀)
           to_field := inferInstance
           to_algebra := inferInstance
           to_isGalois := hGal
           iso := iso }⟩

/-! ## Section 3: Milestone 2A — Gauss's lemma for `ℤ[T][X]` and symmetric evaluation resolvents -/

/-- **Gauss's Lemma for monic polynomials in `ℤ[T][X]`**: a monic polynomial `P ∈ ℤ[T][X]` is
irreducible in `ℤ[T][X]` if and only if its image in `(RatFunc ℚ)[X]` is irreducible. -/
theorem monic_irreducible_iff_toRatFuncPoly {P : ℤ[X][X]} (hP : P.Monic) :
    Irreducible P ↔ Irreducible (toRatFuncPoly P) := by
  letI : Algebra ℤ[X] (RatFunc ℚ) := intPolyToRatFunc.toAlgebra
  have hfrac : IsFractionRing ℤ[X] (RatFunc ℚ) :=
    { map_units := fun y => by
        have hy : (y : ℤ[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
        have hne : intPolyToRatFunc (y : ℤ[X]) ≠ 0 := fun h0 =>
          hy (intPolyToRatFunc_injective (by rw [h0, map_zero]))
        exact isUnit_iff_ne_zero.mpr hne
      surj := fun z => by
        obtain ⟨d, a, hd, hda⟩ := exists_intPoly_mul_eq z
        refine ⟨(a, ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩), ?_⟩
        change z * intPolyToRatFunc d = intPolyToRatFunc a
        rw [mul_comm, hda]
      exists_of_eq := fun {x y} hxy => by
        refine ⟨1, ?_⟩
        have : x = y := intPolyToRatFunc_injective hxy
        simp [this] }
  haveI : IsFractionRing ℤ[X] (RatFunc ℚ) := hfrac
  haveI : IsIntegrallyClosed ℤ[X] := UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact hP.irreducible_iff_irreducible_map_fraction_map

/-- Every monic polynomial in `ℤ[T][X]` factors as a product of monic polynomials in `ℤ[T][X]` of
positive degree whose `RatFunc ℚ`-images are irreducible. -/
theorem exists_monic_irreducible_factors (R : ℤ[X][X]) (hR : R.Monic) :
    ∃ L : List ℤ[X][X],
      R = L.prod ∧ ∀ g ∈ L, g.Monic ∧ 1 ≤ g.natDegree ∧ Irreducible (toRatFuncPoly g) := by
  induction hn : R.natDegree using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases h0 : n = 0
    · refine ⟨[], ?_, fun _ hg => nomatch hg⟩
      rw [List.prod_nil]
      exact Polynomial.eq_one_of_monic_natDegree_zero hR (by omega)
    · have hpos : 1 ≤ R.natDegree := by omega
      by_cases hirr : Irreducible (toRatFuncPoly R)
      · refine ⟨[R], by simp, ?_⟩
        intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        exact ⟨hR, hpos, hirr⟩
      · have hnotIrr : ¬ Irreducible R := fun h => hirr ((monic_irreducible_iff_toRatFuncPoly hR).mp h)
        have hnotUnit : ¬ IsUnit R := by
          intro hu
          have hdeg0 : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        rw [irreducible_iff] at hnotIrr
        push Not at hnotIrr
        obtain ⟨A, B, hAB, hAu, hBu⟩ := hnotIrr hnotUnit
        have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hAB, hR.leadingCoeff]
        let u : (ℤ[X])ˣ :=
          { val := A.leadingCoeff
            inv := B.leadingCoeff
            val_inv := hlc
            inv_val := by rw [mul_comm, hlc] }
        let A₁ : ℤ[X][X] := Polynomial.C u.inv * A
        let B₁ : ℤ[X][X] := Polynomial.C u.val * B
        have hA₁_monic : A₁.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact u.inv_val
        have hB₁_monic : B₁.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact u.val_inv
        have hprod : A₁ * B₁ = R := by
          dsimp only [A₁, B₁]
          calc Polynomial.C u.inv * A * (Polynomial.C u.val * B)
              = Polynomial.C (u.inv * u.val) * (A * B) := by
                rw [map_mul]; ring
            _ = Polynomial.C (1 : ℤ[X]) * R := by rw [u.inv_val, hAB]
            _ = R := by rw [map_one, one_mul]
        have hA₁_pos : 1 ≤ A₁.natDegree := by
          by_contra hlt
          have hd0 : A₁.natDegree = 0 := by omega
          have hA₁_one : A₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hA₁_monic hd0
          have hA_eq : A = Polynomial.C u.val := by
            calc A = Polynomial.C u.val * A₁ := by
                  dsimp only [A₁]
                  rw [← mul_assoc, ← map_mul, u.val_inv, map_one, one_mul]
              _ = Polynomial.C u.val := by rw [hA₁_one, mul_one]
          exact hAu (hA_eq ▸ u.isUnit.map Polynomial.C)
        have hB₁_pos : 1 ≤ B₁.natDegree := by
          by_contra hlt
          have hd0 : B₁.natDegree = 0 := by omega
          have hB₁_one : B₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB₁_monic hd0
          have hB_eq : B = Polynomial.C u.inv := by
            calc B = Polynomial.C u.inv * B₁ := by
                  dsimp only [B₁]
                  rw [← mul_assoc, ← map_mul, u.inv_val, map_one, one_mul]
              _ = Polynomial.C u.inv := by rw [hB₁_one, mul_one]
          exact hBu (hB_eq ▸ (u⁻¹).isUnit.map Polynomial.C)
        have hdeg_add : A₁.natDegree + B₁.natDegree = n := by
          rw [← Polynomial.natDegree_mul hA₁_monic.ne_zero hB₁_monic.ne_zero, hprod, hn]
        obtain ⟨LA, hLA_prod, hLA_mem⟩ := ih A₁.natDegree (by omega) A₁ hA₁_monic rfl
        obtain ⟨LB, hLB_prod, hLB_mem⟩ := ih B₁.natDegree (by omega) B₁ hB₁_monic rfl
        refine ⟨LA ++ LB, ?_, ?_⟩
        · rw [List.prod_append, ← hLA_prod, ← hLB_prod, hprod]
        · intro g hg
          rcases List.mem_append.mp hg with hA | hB
          · exact hLA_mem g hA
          · exact hLB_mem g hB

/-- The symmetric multivariate polynomial
`∏_{|I|=r} (Y - ∏_{i ∈ I} (c - Z_i)) ∈ (ℤ[Y])[Z_0, …, Z_{n-1}]`. -/
private noncomputable def symmResolventMv (n r : ℕ) (c : ℤ) : MvPolynomial (Fin n) ℤ[X] :=
  ∏ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    (MvPolynomial.C Polynomial.X -
      ∏ i ∈ I, (MvPolynomial.C (Polynomial.C c) - MvPolynomial.X i))

private theorem symmResolventMv_isSymmetric (n r : ℕ) (c : ℤ) :
    (symmResolventMv n r c).IsSymmetric := by
  intro e
  unfold symmResolventMv
  rw [map_prod]
  let eSet : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun I => I.map e.toEmbedding
      invFun := fun I => I.map e.symm.toEmbedding
      left_inv := fun I => by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          have : z = x := by simpa using hy
          exact this ▸ hz
        · intro hx
          exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      right_inv := fun I => by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          have : z = x := by simpa using hy
          exact this ▸ hz
        · intro hx
          exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩ }
  refine Finset.prod_equiv eSet ?_ ?_
  · intro I
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, eSet, Equiv.coe_fn_mk,
      Finset.card_map]
  · intro I _
    rw [map_sub, MvPolynomial.rename_C, map_prod]
    congr 1
    change ∏ i ∈ I, (MvPolynomial.rename e) (MvPolynomial.C (Polynomial.C c) - MvPolynomial.X i) =
      ∏ i ∈ I.map e.toEmbedding, (MvPolynomial.C (Polynomial.C c) - MvPolynomial.X i)
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_sub, MvPolynomial.rename_C, MvPolynomial.rename_X]
    rfl

/-- The universal resolvent polynomial expressed in the elementary symmetric polynomials
`e₁, …, eₙ` via the Fundamental Theorem of Symmetric Polynomials. -/
private noncomputable def resolventUniversal (n r : ℕ) (c : ℤ) :
    MvPolynomial (Fin (Fintype.card (Fin n))) ℤ[X] :=
  (MvPolynomial.esymmAlgEquiv (σ := Fin n) ℤ[X] rfl).symm
    ⟨symmResolventMv n r c, symmResolventMv_isSymmetric n r c⟩

/-- Evaluate the `(n, r, c)` evaluation-resolvent on any polynomial `f ∈ A[X]` over any
commutative ring `A`. When `f` is monic of degree `n` splitting as `∏ (X - α_i)`, this equals
`∏_{|I|=r} (X - ∏_{i ∈ I} (c - α_i))`. -/
private noncomputable def evalResolvent {A : Type*} [CommRing A] (n r : ℕ) (c : ℤ) (f : A[X]) : A[X] :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom A))
    (fun i : Fin (Fintype.card (Fin n)) =>
      Polynomial.C ((-1 : A) ^ (i.1 + 1) * f.coeff (n - (i.1 + 1))))
    (resolventUniversal n r c)

/-- Functoriality of `evalResolvent` under any ring homomorphism `φ : A →+* B`. -/
private theorem map_evalResolvent {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (n r : ℕ) (c : ℤ) (f : A[X]) :
    (evalResolvent n r c f).map φ = evalResolvent n r c (f.map φ) := by
  unfold evalResolvent
  change (Polynomial.mapRingHom φ)
    (MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom A)) _ _) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext1
    · refine RingHom.ext fun z => ?_
      change ((Polynomial.C z : ℤ[X]).map (Int.castRingHom A)).map φ =
        (Polynomial.C z : ℤ[X]).map (Int.castRingHom B)
      rw [Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
      congr 1
      change φ (z : A) = (z : B)
      exact map_intCast φ z
    · change ((Polynomial.X : ℤ[X]).map (Int.castRingHom A)).map φ =
        (Polynomial.X : ℤ[X]).map (Int.castRingHom B)
      rw [Polynomial.map_X, Polynomial.map_X, Polynomial.map_X]
  · funext i
    change (Polynomial.C ((-1 : A) ^ (i.1 + 1) * f.coeff (n - (i.1 + 1)))).map φ =
      Polynomial.C ((-1 : B) ^ (i.1 + 1) * (f.map φ).coeff (n - (i.1 + 1)))
    rw [Polynomial.map_C, map_mul, map_pow, map_neg, map_one, Polynomial.coeff_map]

private theorem multiset_map_esymm {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (s : Multiset R) (k : ℕ) :
    (s.map φ).esymm k = φ (s.esymm k) := by
  unfold Multiset.esymm
  rw [map_multiset_sum, Multiset.map_map, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  simp only [Function.comp_apply, map_multiset_prod]

/-- Splitting formula for `evalResolvent`: whenever `f = ∏ i : Fin n, (X - C (α i))` over a
commutative ring `A`, `evalResolvent n r c f = ∏_{|I|=r} (X - C (∏_{i ∈ I} (c - α i)))`. -/
private theorem evalResolvent_eq_prod_of_eq_prod {A : Type*} [CommRing A] (n r : ℕ) (c : ℤ)
    (α : Fin n → A) (f : A[X]) (hf : f = ∏ i : Fin n, (X - Polynomial.C (α i))) :
    evalResolvent n r c f =
      ∏ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (X - Polynomial.C (∏ i ∈ I, ((c : A) - α i))) := by
  letI : Algebra ℤ[X] A[X] := (Polynomial.mapRingHom (Int.castRingHom A)).toAlgebra
  let s : Multiset A := Finset.univ.val.map α
  let sPoly : Multiset A[X] := Finset.univ.val.map (fun i => Polynomial.C (α i))
  have hs_card : s.card = n := by
    simp only [s, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hf_ms : f = (s.map fun t => X - Polynomial.C t).prod := by
    rw [hf, Multiset.map_map]
    exact Finset.prod_eq_multiset_prod Finset.univ (fun i => X - Polynomial.C (α i))
  have hesymm_eq : ∀ i : Fin (Fintype.card (Fin n)),
      Polynomial.C ((-1 : A) ^ (i.1 + 1) * f.coeff (n - (i.1 + 1))) = sPoly.esymm (i.1 + 1) := by
    intro i
    have hi_lt : i.1 < n := lt_of_lt_of_eq i.2 (Fintype.card_fin n)
    have hk : n - (i.1 + 1) ≤ s.card := by rw [hs_card]; exact Nat.sub_le n (i.1 + 1)
    have hcoeff := Multiset.prod_X_sub_C_coeff s hk
    rw [← hf_ms, hs_card, Nat.sub_sub_self (Nat.succ_le_of_lt hi_lt)] at hcoeff
    have hval : (-1 : A) ^ (i.1 + 1) * f.coeff (n - (i.1 + 1)) = s.esymm (i.1 + 1) := by
      rw [hcoeff, ← mul_assoc, ← mul_pow]
      have hsq : (-1 : A) * (-1 : A) = 1 := by ring
      rw [hsq, one_pow, one_mul]
    rw [hval]
    have hsPoly_eq : sPoly = s.map Polynomial.C := by
      simp only [sPoly, s, Multiset.map_map]; rfl
    rw [hsPoly_eq]
    exact (multiset_map_esymm Polynomial.C s (i.1 + 1)).symm
  have hfun_eq : (fun i : Fin (Fintype.card (Fin n)) =>
      Polynomial.C ((-1 : A) ^ (i.1 + 1) * f.coeff (n - (i.1 + 1)))) =
      (fun i : Fin (Fintype.card (Fin n)) => sPoly.esymm (i.1 + 1)) := funext hesymm_eq
  have heval_eq : evalResolvent n r c f =
      MvPolynomial.aeval (fun i : Fin n => Polynomial.C (α i)) (symmResolventMv n r c) := by
    unfold evalResolvent resolventUniversal
    rw [hfun_eq]
    have h1 := MvPolynomial.symmetricSubalgebra.aevalMultiset_map (σ := Fin n) (R := ℤ[X])
      (S := A[X]) (fun i => Polynomial.C (α i))
      ⟨symmResolventMv n r c, symmResolventMv_isSymmetric n r c⟩
    rw [MvPolynomial.symmetricSubalgebra.aevalMultiset_apply] at h1
    exact h1
  rw [heval_eq]
  unfold symmResolventMv
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro I _
  rw [map_sub, MvPolynomial.aeval_C, map_prod]
  have hX : (algebraMap ℤ[X] A[X]) Polynomial.X = Polynomial.X := by
    change (Polynomial.X : ℤ[X]).map (Int.castRingHom A) = Polynomial.X
    exact Polynomial.map_X _
  rw [hX]
  congr 1
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_sub]
  congr 1
  change (Polynomial.C c : ℤ[X]).map (Int.castRingHom A) = Polynomial.C (c : A)
  rw [Polynomial.map_C]
  rfl

/-- Helper: if `p.map φ ∣ q.map φ` for a ring hom `φ : F →+* E` between fields, then `p ∣ q`. -/
private theorem dvd_of_map_dvd_map {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {p q : F[X]} (hp : p ≠ 0) (hdvd : p.map φ ∣ q.map φ) : p ∣ q := by
  have hrem_div : q % p + p * (q / p) = q := by
    rw [add_comm]
    exact EuclideanDomain.div_add_mod q p
  have hrem_dvd : p.map φ ∣ (q % p).map φ := by
    have hsum : (q % p).map φ + p.map φ * (q / p).map φ = q.map φ := by
      rw [← Polynomial.map_mul, ← Polynomial.map_add, hrem_div]
    have hdiff : (q % p).map φ = q.map φ - p.map φ * (q / p).map φ := eq_sub_of_add_eq hsum
    rw [hdiff]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hrem_zero : q % p = 0 := by
    by_contra hne
    have hne_map : (q % p).map φ ≠ 0 := by
      intro h0
      exact hne (Polynomial.map_injective φ φ.injective (by rw [h0, Polynomial.map_zero]))
    have hle : (p.map φ).degree ≤ ((q % p).map φ).degree :=
      Polynomial.degree_le_of_dvd hrem_dvd hne_map
    rw [Polynomial.degree_map_eq_of_injective φ.injective,
      Polynomial.degree_map_eq_of_injective φ.injective] at hle
    exact not_lt_of_ge hle (Polynomial.degree_mod_lt q hp)
  refine ⟨q / p, ?_⟩
  conv_lhs => rw [← hrem_div, hrem_zero, zero_add]

private theorem list_prod_eq_fin_prod {R : Type*} [CommMonoid R] (l : List R) :
    l.prod = ∏ i : Fin l.length, l[i.1] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, Fin.prod_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

/-- Helper: a monic polynomial splitting over a field `E` equals `∏ i : Fin n, (X - C (α i))`. -/
private theorem exists_roots_eq_prod {E : Type*} [Field E] {p : E[X]}
    (hp_monic : p.Monic) (hsplit : p.Splits) :
    ∃ α : Fin p.natDegree → E, p = ∏ i : Fin p.natDegree, (X - Polynomial.C (α i)) := by
  classical
  have hcard : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
  let l : List E := p.roots.toList
  have hl_len : l.length = p.natDegree := by
    rw [Multiset.length_toList, hcard]
  refine ⟨fun i => l[i.1]'(hl_len.symm ▸ i.2), ?_⟩
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hp_monic.leadingCoeff, map_one, one_mul] at hfac
  conv_lhs => rw [← hfac]
  have hms : (p.roots.map fun a => X - Polynomial.C a).prod =
      (l.map fun a => X - Polynomial.C a).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rw [hms, list_prod_eq_fin_prod]
  have hlen' : (l.map fun a => X - Polynomial.C a).length = p.natDegree := by
    rw [List.length_map, hl_len]
  refine Finset.prod_equiv (finCongr hlen') (fun _ => by simp) ?_
  intro i _
  simp only [List.getElem_map, finCongr_apply, Fin.val_cast]

/-- **Stage 2A (Reduction of irreducibility preservation to avoiding rational roots).**
For any monic polynomial `f ∈ ℤ[T][X]` of `X`-degree `≥ 1` that is irreducible over `ℚ(T)`,
there exists a finite set `G_f` of monic polynomials `g ∈ ℤ[T][Y]` with `2 ≤ g.natDegree` and
`Irreducible (toRatFuncPoly g)` such that whenever `t₀ ∈ ℤ` has no `g ∈ G_f` with a rational root
at `T = t₀`, the specialized polynomial `specializeRat f t₀` is irreducible over `ℚ`. -/
theorem exists_resolvent_factors_of_irreducible (f : ℤ[X][X]) (hf_monic : f.Monic)
    (hf_deg : 1 ≤ f.natDegree) (hf_irr : Irreducible (toRatFuncPoly f)) :
    ∃ Gf : Finset ℤ[X][X],
      (∀ g ∈ Gf, g.Monic ∧ 2 ≤ g.natDegree ∧ Irreducible (toRatFuncPoly g)) ∧
      ∀ t₀ : ℤ, (∀ g ∈ Gf, ∀ y : ℚ, ¬ (specializeRat g t₀).IsRoot y) →
        Irreducible (specializeRat f t₀) := by
  classical
  let n : ℕ := f.natDegree
  -- Case `n = 1`: linear monic polynomial is always irreducible over `ℚ`.
  by_cases hn1 : n = 1
  · refine ⟨(∅ : Finset ℤ[X][X]), fun _ hg => False.elim (Finset.notMem_empty _ hg), fun t₀ _ => ?_⟩
    apply Polynomial.irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree (specializeRat_monic hf_monic t₀).ne_zero,
      specializeRat_natDegree hf_monic t₀]
    exact congrArg Nat.cast hn1
  have hn2 : 2 ≤ n := by omega
  -- Split `toRatFuncPoly f` in its splitting field `Ω`.
  let fF : (RatFunc ℚ)[X] := toRatFuncPoly f
  let Ω := fF.SplittingField
  let ιF : RatFunc ℚ →+* Ω := algebraMap (RatFunc ℚ) Ω
  have hfF_monic : fF.Monic := toRatFuncPoly_monic hf_monic
  have hfF_deg : fF.natDegree = n := toRatFuncPoly_natDegree hf_monic
  have hmap_monic : (fF.map ιF).Monic := hfF_monic.map ιF
  have hmap_deg : (fF.map ιF).natDegree = n := by rw [hfF_monic.natDegree_map, hfF_deg]
  obtain ⟨α', hα'⟩ := exists_roots_eq_prod hmap_monic (Polynomial.SplittingField.splits fF)
  let α : Fin n → Ω := fun i => α' (i.cast hmap_deg.symm)
  have hfΩ : fF.map ιF = ∏ i : Fin n, (X - Polynomial.C (α i)) := by
    rw [hα']
    refine Finset.prod_equiv (finCongr hmap_deg) (fun _ => by simp) ?_
    intro i _
    congr 3
  -- For each proper factor degree `r ∈ {1, …, n - 1}`, find `c_r ∈ ℤ` so no partial product
  -- `h_I(c_r)` lies in `RatFunc ℚ`.
  have hex_c : ∀ r : Fin n, 1 ≤ r.1 →
      ∃ c : ℤ, ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r.1,
        (∏ i ∈ I, ((c : Ω) - α i)) ∉ Set.range ιF := by
    intro r hr_pos
    -- For each `I` of size `r`, the bad set `{c : ℤ | h_I(c) ∈ range ιF}` is finite (at most `r`).
    have hbad_fin : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r.1,
        Set.Finite {c : ℤ | (∏ i ∈ I, ((c : Ω) - α i)) ∈ Set.range ιF} := by
      intro I hI
      have hI_card : I.card = r.1 := (Finset.mem_powersetCard.mp hI).2
      let hI_poly : Polynomial Ω := ∏ i ∈ I, (X - Polynomial.C (α i))
      have hhI_monic : hI_poly.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)
      have hhI_deg : hI_poly.natDegree = r.1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)]
        simp [hI_card]
      have hhI_dvd : hI_poly ∣ fF.map ιF := by
        rw [hfΩ]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ I)
      -- If the set were infinite, pick `r + 1` distinct integers in it and apply Lagrange interpolation.
      by_contra hinf
      obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (r.1 + 1)
      have hv_exists : ∀ c : S, ∃ v : RatFunc ℚ, ιF v = ∏ i ∈ I, (((c : ℤ) : Ω) - α i) :=
        fun c => hS_sub c.2
      choose v hv using hv_exists
      let nodes : S → RatFunc ℚ := fun c => ((c : ℤ) : RatFunc ℚ)
      have hnodes_inj : Set.InjOn nodes (Finset.univ : Finset S) := by
        intro c₁ _ c₂ _ heq
        exact Subtype.ext (Int.cast_injective heq)
      let p : (RatFunc ℚ)[X] := Lagrange.interpolate Finset.univ nodes v
      have hp_deg_lt : p.degree < (r.1 + 1 : ℕ) := by
        have hlt := Lagrange.degree_interpolate_lt v hnodes_inj
        rwa [Finset.card_univ, Fintype.card_coe, hS_card] at hlt
      have hp_natDeg_le : p.natDegree ≤ r.1 := by
        by_cases hp0 : p = 0
        · rw [hp0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · have hlt : p.natDegree < r.1 + 1 := (Polynomial.degree_lt_iff_coeff_zero _ _).mp hp_deg_lt
            |> fun h => Nat.lt_of_not_ge fun hge =>
              Polynomial.leadingCoeff_ne_zero.mpr hp0 (h p.natDegree hge)
          omega
      have hdiff_zero : hI_poly - p.map ιF = 0 := by
        by_contra hne
        have hdiff_natDeg : (hI_poly - p.map ιF).natDegree ≤ r.1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hhI_deg) ?_)
          exact (Polynomial.natDegree_map_le).trans hp_natDeg_le
        have hroots_sub : S.image (fun c : ℤ => (c : Ω)) ⊆ (hI_poly - p.map ιF).roots.toFinset := by
          intro x hx
          obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
            Polynomial.eval_sub, Polynomial.eval_map]
          have h1 : hI_poly.eval (c : Ω) = ∏ i ∈ I, ((c : Ω) - α i) := by
            dsimp only [hI_poly]
            rw [Polynomial.eval_prod]
            apply Finset.prod_congr rfl
            intro i _
            rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          have h2 : p.eval₂ ιF (c : Ω) = ∏ i ∈ I, ((c : Ω) - α i) := by
            have hnode : (c : Ω) = ιF (nodes ⟨c, hcS⟩) := by simp [nodes]
            conv_lhs => rw [hnode]
            rw [Polynomial.eval₂_hom]
            have heval := Lagrange.eval_interpolate_at_node v hnodes_inj (Finset.mem_univ ⟨c, hcS⟩)
            rw [heval]
            exact hv ⟨c, hcS⟩
          rw [h1, h2, sub_self]
        have hcard_le : (S.image (fun c : ℤ => (c : Ω))).card ≤ r.1 :=
          (Finset.card_le_card hroots_sub).trans
            ((Multiset.toFinset_card_le _).trans
              ((Polynomial.card_roots' _).trans hdiff_natDeg))
        have hcard_img : (S.image (fun c : ℤ => (c : Ω))).card = r.1 + 1 := by
          rw [Finset.card_image_of_injective S Int.cast_injective, hS_card]
        omega
      have hp_eq : p.map ιF = hI_poly := (sub_eq_zero.mp hdiff_zero).symm
      have hp_ne : p ≠ 0 := by
        intro h0
        have : hI_poly = 0 := by rw [← hp_eq, h0, Polynomial.map_zero]
        exact hhI_monic.ne_zero this
      have hp_dvd : p ∣ fF := dvd_of_map_dvd_map ιF hp_ne (hp_eq ▸ hhI_dvd)
      have hp_deg : p.natDegree = r.1 := by
        rw [← Polynomial.natDegree_map_eq_of_injective ιF.injective p, hp_eq, hhI_deg]
      obtain ⟨q, hq⟩ := hp_dvd
      rcases hf_irr.isUnit_or_isUnit hq with hu | hu
      · have : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hq_ne : q ≠ 0 := hu.ne_zero
        have hfn : fF.natDegree = p.natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hp_ne hq_ne]
        omega
    -- Union of finitely many finite sets is finite, hence cannot cover `ℤ`.
    have hunion_fin : (⋃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r.1,
        {c : ℤ | (∏ i ∈ I, ((c : Ω) - α i)) ∈ Set.range ιF}).Finite :=
      (Finset.finite_toSet _).biUnion hbad_fin
    obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
    refine ⟨c, fun I hI hmem => hc.2 ?_⟩
    exact Set.mem_biUnion hI hmem
  -- For each `r : {r : Fin n // 1 ≤ r.1}`, pick `c r`, form `R r = evalResolvent n r c f`,
  -- and factor `R r` into monic irreducible polynomials of degree `≥ 2`.
  let RIdx := {r : Fin n // 1 ≤ r.1}
  choose cOf hcOf using fun r : RIdx => hex_c r.1 r.2
  let R : RIdx → ℤ[X][X] := fun r => evalResolvent n r.1.1 (cOf r) f
  have hR_split : ∀ r : RIdx, (toRatFuncPoly (R r)).map ιF =
      ∏ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r.1.1,
        (X - Polynomial.C (∏ i ∈ I, (((cOf r : ℤ) : Ω) - α i))) := fun r => by
    dsimp only [R, toRatFuncPoly]
    rw [map_evalResolvent, map_evalResolvent]
    exact evalResolvent_eq_prod_of_eq_prod n r.1.1 (cOf r) α (fF.map ιF) hfΩ
  have hR_monic : ∀ r : RIdx, (R r).Monic := fun r => by
    have hm : ((toRatFuncPoly (R r)).map ιF).Monic := by
      rw [hR_split r]
      exact Polynomial.monic_prod_of_monic _ _ fun I _ => Polynomial.monic_X_sub_C _
    have hinj : Function.Injective (ιF.comp intPolyToRatFunc) :=
      ιF.injective.comp intPolyToRatFunc_injective
    rw [toRatFuncPoly, Polynomial.map_map] at hm
    exact Polynomial.monic_of_injective hinj hm
  have hR_no_root : ∀ r : RIdx, ∀ u : RatFunc ℚ, ¬ (toRatFuncPoly (R r)).IsRoot u := by
    intro r u hu
    have hΩ_root : ((toRatFuncPoly (R r)).map ιF).IsRoot (ιF u) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, hu, map_zero]
    rw [hR_split r, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hΩ_root
    obtain ⟨I, hI, hI0⟩ := hΩ_root
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hI0
    exact hcOf r I hI ⟨u, hI0⟩
  choose Lf hLf_prod hLf_mem using fun r : RIdx => exists_monic_irreducible_factors (R r) (hR_monic r)
  have hLf_deg2 : ∀ (r : RIdx), ∀ g ∈ Lf r, 2 ≤ g.natDegree := by
    intro r g hg
    obtain ⟨hg_monic, hg_pos, _⟩ := hLf_mem r g hg
    by_contra hlt
    have hg1 : g.natDegree = 1 := by omega
    let gF : (RatFunc ℚ)[X] := toRatFuncPoly g
    have hgF_monic : gF.Monic := toRatFuncPoly_monic hg_monic
    have hgF_deg : gF.natDegree = 1 := by rw [toRatFuncPoly_natDegree hg_monic, hg1]
    have hgF_eq : gF = X + Polynomial.C (gF.coeff 0) :=
      Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hgF_deg))
        |> fun h => by
          rw [show gF.coeff 1 = 1 from hgF_deg ▸ hgF_monic.leadingCoeff, map_one, one_mul] at h
          exact h
    have hroot_g : gF.IsRoot (-gF.coeff 0) := by
      rw [Polynomial.IsRoot]
      conv_lhs => rhs; rw [hgF_eq]
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel]
    have hdvd : g ∣ R r := by
      rw [hLf_prod r]
      exact List.dvd_prod hg
    obtain ⟨W, hW⟩ := hdvd
    have hroot_R : (toRatFuncPoly (R r)).IsRoot (-gF.coeff 0) := by
      rw [hW, toRatFuncPoly, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
      change gF.eval (-gF.coeff 0) * _ = 0
      rw [hroot_g, zero_mul]
    exact hR_no_root r (-gF.coeff 0) hroot_R
  -- Collect all factors across all `r : RIdx`.
  let Gf : Finset ℤ[X][X] := Finset.univ.biUnion fun r : RIdx => (Lf r).toFinset
  refine ⟨Gf, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, -, hgr⟩ := Finset.mem_biUnion.mp hg
    have hgL : g ∈ Lf r := List.mem_toFinset.mp hgr
    obtain ⟨hm, -, hi⟩ := hLf_mem r g hgL
    exact ⟨hm, hLf_deg2 r g hgL, hi⟩
  · -- Prove that avoiding rational roots of all `g ∈ Gf` preserves irreducibility of `specializeRat f t₀`.
    intro t₀ hno
    let f₀ : ℚ[X] := specializeRat f t₀
    have hf₀_monic : f₀.Monic := specializeRat_monic hf_monic t₀
    have hf₀_deg : f₀.natDegree = n := specializeRat_natDegree hf_monic t₀
    have hf₀_notUnit : ¬ IsUnit f₀ := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    rw [irreducible_iff]
    refine ⟨hf₀_notUnit, ?_⟩
    intro A B hAB
    change f₀ = A * B at hAB
    by_contra hnot
    push Not at hnot
    obtain ⟨hAu, hBu⟩ := hnot
    have hA_ne : A ≠ 0 := fun h0 => hf₀_monic.ne_zero (by rw [hAB, h0, zero_mul])
    have hB_ne : B ≠ 0 := fun h0 => hf₀_monic.ne_zero (by rw [hAB, h0, mul_zero])
    have hA_pos : 1 ≤ A.natDegree := by
      by_contra hlt
      have hd0 : A.natDegree = 0 := by omega
      exact hAu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hA_ne, hd0]; rfl))
    have hB_pos : 1 ≤ B.natDegree := by
      by_contra hlt
      have hd0 : B.natDegree = 0 := by omega
      exact hBu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hB_ne, hd0]; rfl))
    -- Rescale `A, B` to be monic `A₁, B₁` with `A₁ * B₁ = f₀`.
    let A₁ : ℚ[X] := Polynomial.C A.leadingCoeff⁻¹ * A
    let B₁ : ℚ[X] := Polynomial.C B.leadingCoeff⁻¹ * B
    have hA₁_monic : A₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)]
    have hB₁_monic : B₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hB_ne)]
    have hA₁_deg : A₁.natDegree = A.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA_ne))
    have hB₁_deg : B₁.natDegree = B.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB_ne))
    have hprod₁ : A₁ * B₁ = f₀ := by
      have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hAB, hf₀_monic.leadingCoeff]
      have hlc_inv : A.leadingCoeff⁻¹ * B.leadingCoeff⁻¹ = 1 := by
        rw [← mul_inv, hlc, inv_one]
      dsimp only [A₁, B₁]
      calc Polynomial.C A.leadingCoeff⁻¹ * A * (Polynomial.C B.leadingCoeff⁻¹ * B)
          = Polynomial.C (A.leadingCoeff⁻¹ * B.leadingCoeff⁻¹) * (A * B) := by rw [map_mul]; ring
        _ = f₀ := by rw [hlc_inv, map_one, one_mul, ← hAB]
    have hdeg_sum : A₁.natDegree + B₁.natDegree = n := by
      rw [← Polynomial.natDegree_mul hA₁_monic.ne_zero hB₁_monic.ne_zero, hprod₁, hf₀_deg]
    have hA₁_lt_n : A₁.natDegree < n := by omega
    have hA₁_ge_1 : 1 ≤ A₁.natDegree := by omega
    let r : RIdx := ⟨⟨A₁.natDegree, hA₁_lt_n⟩, hA₁_ge_1⟩
    have hr_val : r.1.1 = A₁.natDegree := rfl
    -- Split `f₀ = A₁ * B₁` in `f₀.SplittingField` to show `A₁.eval (cOf r)` is a root of `R r` at `t₀`.
    let Ω₀ := f₀.SplittingField
    let ι₀ : ℚ →+* Ω₀ := algebraMap ℚ Ω₀
    have hf₀_split : (f₀.map ι₀).Splits := Polynomial.SplittingField.splits f₀
    have hprod_map : A₁.map ι₀ * B₁.map ι₀ = f₀.map ι₀ := by rw [← Polynomial.map_mul, hprod₁]
    have hA₁_split : (A₁.map ι₀).Splits :=
      Polynomial.Splits.of_dvd hf₀_split (hf₀_monic.map ι₀).ne_zero ⟨B₁.map ι₀, hprod_map.symm⟩
    have hB₁_split : (B₁.map ι₀).Splits :=
      Polynomial.Splits.of_dvd hf₀_split (hf₀_monic.map ι₀).ne_zero
        ⟨A₁.map ι₀, by rw [mul_comm, hprod_map]⟩
    obtain ⟨βA, hβA⟩ := exists_roots_eq_prod (hA₁_monic.map ι₀) hA₁_split
    obtain ⟨βB, hβB⟩ := exists_roots_eq_prod (hB₁_monic.map ι₀) hB₁_split
    have hdegA : (A₁.map ι₀).natDegree = r.1.1 := hA₁_monic.natDegree_map ι₀
    have hdegB : (B₁.map ι₀).natDegree = B₁.natDegree := hB₁_monic.natDegree_map ι₀
    have hdegB_sub : (B₁.map ι₀).natDegree = n - r.1.1 := by omega
    let β : Fin n → Ω₀ := fun i =>
      if hi : i.1 < r.1.1 then βA ⟨i.1, by omega⟩
      else βB ⟨i.1 - r.1.1, by omega⟩
    let I₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r.1.1
    have hI₀_card : I₀.card = r.1.1 := by
      have hbij : I₀.card = (Finset.univ : Finset (Fin r.1.1)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, lt_trans j.2 r.1.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hI₀_mem : I₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard r.1.1 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I₀, hI₀_card⟩
    have hA_prod : A₁.map ι₀ = ∏ i ∈ I₀, (X - Polynomial.C (β i)) := by
      rw [hβA]
      refine Finset.prod_bij (fun j _ => ⟨j.1, lt_trans (lt_of_lt_of_eq j.2 hdegA) r.1.2⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_eq j.2 hdegA⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
          Finset.mem_univ _, rfl⟩)
        (fun j _ => ?_)
      have hj : j.1 < r.1.1 := lt_of_lt_of_eq j.2 hdegA
      dsimp only [β]
      rw [dite_eq_left_of_eq_true (eq_true hj)]
    have hB_prod : B₁.map ι₀ = ∏ i ∈ I₀ᶜ, (X - Polynomial.C (β i)) := by
      rw [hβB]
      refine Finset.prod_bij (fun j _ => ⟨r.1.1 + j.1, by omega⟩)
        (fun j _ => Finset.mem_compl.mpr (fun hm => by
          have := (Finset.mem_filter.mp hm).2; dsimp at this; omega))
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => ?_)
        (fun j _ => ?_)
      · have hnotlt : ¬ i.1 < r.1.1 := fun h =>
          (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine ⟨⟨i.1 - r.1.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · have hnotlt : ¬ r.1.1 + j.1 < r.1.1 := by omega
        dsimp only [β]
        rw [dite_eq_right_of_eq_false (eq_false hnotlt)]
        congr 3
        ext
        dsimp
        omega
    have hf₀_prod : f₀.map ι₀ = ∏ i : Fin n, (X - Polynomial.C (β i)) := by
      rw [← hprod_map, hA_prod, hB_prod, Finset.prod_mul_prod_compl]
    let y₀ : ℚ := A₁.eval (cOf r : ℚ)
    have hy₀_img : ι₀ y₀ = ∏ i ∈ I₀, (((cOf r : ℤ) : Ω₀) - β i) := by
      dsimp only [y₀]
      have h1 : ι₀ (A₁.eval (cOf r : ℚ)) = (A₁.map ι₀).eval (((cOf r : ℤ) : Ω₀)) := by
        rw [Polynomial.eval_map, ← map_intCast ι₀ (cOf r), Polynomial.eval₂_hom]
      rw [h1, hA_prod, Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hR₀_rootΩ : ((specializeRat (R r) t₀).map ι₀).IsRoot (ι₀ y₀) := by
      dsimp only [R, specializeRat]
      rw [map_evalResolvent, map_evalResolvent]
      change (evalResolvent n r.1.1 (cOf r) (f₀.map ι₀)).IsRoot (ι₀ y₀)
      rw [evalResolvent_eq_prod_of_eq_prod n r.1.1 (cOf r) β (f₀.map ι₀) hf₀_prod,
        Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      refine ⟨I₀, hI₀_mem, ?_⟩
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hy₀_img, sub_self]
    have hR₀_root : (specializeRat (R r) t₀).IsRoot y₀ := by
      apply ι₀.injective
      rw [map_zero]
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at hR₀_rootΩ
      exact hR₀_rootΩ
    have hprod_spec : specializeRat (R r) t₀ = ((Lf r).map fun g => specializeRat g t₀).prod := by
      rw [hLf_prod r]
      simp only [specializeRat, Polynomial.map_list_prod]
    rw [hprod_spec, Polynomial.IsRoot, Polynomial.eval_list_prod, List.prod_eq_zero_iff] at hR₀_root
    obtain ⟨q, hq_mem, hq0⟩ := List.mem_map.mp hR₀_root
    obtain ⟨g, hgL, rfl⟩ := List.mem_map.mp hq_mem
    have hgGf : g ∈ Gf := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, List.mem_toFinset.mpr hgL⟩
    exact hno g hgGf y₀ hq0

/-! ## Section 4: Milestone 2B — Smooth real branches, implicit derivatives, and HIT over `ℚ` -/

/-! ### 4.1 Real evaluation and formal partial/implicit derivatives of `P ∈ ℤ[T][Y]` -/

/-- Evaluate `p ∈ ℤ[T]` at a real number `t : ℝ`. -/
private noncomputable def evalRealPoly (p : ℤ[X]) (t : ℝ) : ℝ :=
  (p.map (Int.castRingHom ℝ)).eval t

/-- The ring homomorphism `ℤ[T] →+* ℝ` given by evaluation at `t : ℝ`. -/
private noncomputable def evalIntToReal (t : ℝ) : ℤ[X] →+* ℝ :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))

/-- Specialize the inner variable `T ↦ t : ℝ` of `P ∈ ℤ[T][Y]` to obtain a polynomial in `ℝ[Y]`. -/
private noncomputable def specReal (P : ℤ[X][X]) (t : ℝ) : ℝ[X] :=
  P.map (evalIntToReal t)

/-- Evaluate `P ∈ ℤ[T][Y]` at `(t, y) ∈ ℝ × ℝ`. -/
private noncomputable def evalReal (P : ℤ[X][X]) (t y : ℝ) : ℝ :=
  (specReal P t).eval y

/-- Formal partial derivative `∂_Y P` of `P ∈ ℤ[T][Y]`. -/
private noncomputable def derivY (P : ℤ[X][X]) : ℤ[X][X] :=
  Polynomial.derivative P

/-- Formal partial derivative `∂_T P` of `P ∈ ℤ[T][Y]`, differentiating each `T`-coefficient. -/
private noncomputable def derivT (P : ℤ[X][X]) : ℤ[X][X] :=
  ∑ k ∈ P.support, Polynomial.monomial k (Polynomial.derivative (P.coeff k))

private theorem evalIntToReal_apply (t : ℝ) (p : ℤ[X]) :
    evalIntToReal t p = evalRealPoly p t := rfl

private theorem evalReal_add (P Q : ℤ[X][X]) (t y : ℝ) :
    evalReal (P + Q) t y = evalReal P t y + evalReal Q t y := by
  simp only [evalReal, specReal, Polynomial.map_add, Polynomial.eval_add]

private theorem evalReal_sub (P Q : ℤ[X][X]) (t y : ℝ) :
    evalReal (P - Q) t y = evalReal P t y - evalReal Q t y := by
  simp only [evalReal, specReal, Polynomial.map_sub, Polynomial.eval_sub]

private theorem evalReal_mul (P Q : ℤ[X][X]) (t y : ℝ) :
    evalReal (P * Q) t y = evalReal P t y * evalReal Q t y := by
  simp only [evalReal, specReal, Polynomial.map_mul, Polynomial.eval_mul]

private theorem evalReal_C (a : ℤ[X]) (t y : ℝ) :
    evalReal (Polynomial.C a) t y = evalRealPoly a t := by
  simp only [evalReal, specReal, Polynomial.map_C, Polynomial.eval_C, evalIntToReal_apply]

private theorem evalReal_X (t y : ℝ) :
    evalReal (Polynomial.X : ℤ[X][X]) t y = y := by
  simp only [evalReal, specReal, Polynomial.map_X, Polynomial.eval_X]

private theorem evalReal_monomial (n : ℕ) (a : ℤ[X]) (t y : ℝ) :
    evalReal (Polynomial.monomial n a) t y = evalRealPoly a t * y ^ n := by
  simp only [evalReal, specReal, Polynomial.map_monomial, Polynomial.eval_monomial,
    evalIntToReal_apply]

private theorem specReal_monic {P : ℤ[X][X]} (hP : P.Monic) (t : ℝ) :
    (specReal P t).Monic := hP.map (evalIntToReal t)

private theorem specReal_natDegree {P : ℤ[X][X]} (hP : P.Monic) (t : ℝ) :
    (specReal P t).natDegree = P.natDegree := hP.natDegree_map (evalIntToReal t)

private theorem specReal_derivY (P : ℤ[X][X]) (t : ℝ) :
    specReal (derivY P) t = Polynomial.derivative (specReal P t) := by
  simp only [specReal, derivY, Polynomial.derivative_map]

private theorem specReal_intCast (P : ℤ[X][X]) (t₀ : ℤ) :
    specReal P (t₀ : ℝ) = (specializeRat P t₀).map (Rat.castHom ℝ) := by
  simp only [specReal, specializeRat, Polynomial.map_map]
  congr 1
  ext1
  · refine RingHom.ext fun z => ?_
    change ((Polynomial.C z : ℤ[X]).map (Int.castRingHom ℝ)).eval (t₀ : ℝ) =
      (Rat.castHom ℝ) (evalIntToRat t₀ (Polynomial.C z))
    simp [evalIntToRat]
  · change ((Polynomial.X : ℤ[X]).map (Int.castRingHom ℝ)).eval (t₀ : ℝ) =
      (Rat.castHom ℝ) (evalIntToRat t₀ Polynomial.X)
    simp [evalIntToRat]

private theorem derivT_coeff (P : ℤ[X][X]) (k : ℕ) :
    (derivT P).coeff k = Polynomial.derivative (P.coeff k) := by
  unfold derivT
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · intro b _ hbk
      rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hbk)]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0, map_zero]
    · intro b hb
      have hbk : b ≠ k := fun h => hk (h ▸ hb)
      rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hbk)]

private theorem derivT_add (P Q : ℤ[X][X]) : derivT (P + Q) = derivT P + derivT Q := by
  ext k
  rw [derivT_coeff, Polynomial.coeff_add, Polynomial.coeff_add, derivT_coeff, derivT_coeff, map_add]

private theorem derivT_monomial (n : ℕ) (a : ℤ[X]) :
    derivT (Polynomial.monomial n a) = Polynomial.monomial n (Polynomial.derivative a) := by
  apply Polynomial.ext
  intro k
  rw [derivT_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs with h
  · rfl
  · exact map_zero (Polynomial.derivative (R := ℤ))

private theorem hasDerivAt_evalRealPoly (a : ℤ[X]) (t : ℝ) :
    HasDerivAt (fun s => evalRealPoly a s) (evalRealPoly (Polynomial.derivative a) t) t := by
  have h := (a.map (Int.castRingHom ℝ)).hasDerivAt t
  rw [Polynomial.derivative_map] at h
  exact h

/-- Chain rule for `s ↦ evalReal P s (y s)` for any `P ∈ ℤ[T][Y]` and differentiable `y : ℝ → ℝ`. -/
private theorem hasDerivAt_evalReal (P : ℤ[X][X]) {y : ℝ → ℝ} {t y' : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => evalReal P s (y s))
      (evalReal (derivT P) t (y t) + evalReal (derivY P) t (y t) * y') t := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have hfun : (fun s => evalReal (P + Q) s (y s)) =
        (fun s => evalReal P s (y s) + evalReal Q s (y s)) :=
      funext fun s => evalReal_add P Q s (y s)
    rw [hfun]
    have hval : evalReal (derivT (P + Q)) t (y t) + evalReal (derivY (P + Q)) t (y t) * y' =
        (evalReal (derivT P) t (y t) + evalReal (derivY P) t (y t) * y') +
        (evalReal (derivT Q) t (y t) + evalReal (derivY Q) t (y t) * y') := by
      rw [derivT_add, derivY, map_add, evalReal_add, evalReal_add]
      change _ + (evalReal (derivY P) t (y t) + evalReal (derivY Q) t (y t)) * y' = _
      ring
    rw [hval]
    exact hP.add hQ
  | monomial n a =>
    have hfun : (fun s => evalReal (Polynomial.monomial n a) s (y s)) =
        (fun s => evalRealPoly a s * (y s) ^ n) :=
      funext fun s => evalReal_monomial n a s (y s)
    rw [hfun]
    have ha := hasDerivAt_evalRealPoly a t
    have hpow := hy.pow n
    have hmul := ha.mul hpow
    convert hmul using 1
    rw [derivT_monomial, evalReal_monomial, derivY, Polynomial.derivative_monomial,
      evalReal_monomial]
    have hcast : evalRealPoly (a * (n : ℤ[X])) t = evalRealPoly a t * (n : ℝ) := by
      unfold evalRealPoly
      rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_natCast, Polynomial.eval_natCast]
    rw [hcast, Pi.pow_apply]
    ring

/-- Formal implicit-derivative numerator polynomials `P_j ∈ ℤ[T][Y]` such that
`y^{(j)}(t) = P_j(t, y(t)) / (g_Y(t, y(t)))^{2j}` along any branch `g(t, y(t)) = 0`. -/
private noncomputable def implicitDerivPoly (g : ℤ[X][X]) : ℕ → ℤ[X][X]
  | 0 => Polynomial.X
  | j + 1 =>
    let P := implicitDerivPoly g j
    let gY := derivY g
    let gT := derivT g
    (derivT P * gY - derivY P * gT) * gY -
      Polynomial.C (Polynomial.C ((2 * j : ℕ) : ℤ)) * P * (derivT gY * gY - derivY gY * gT)

/-- Inductive differentiation formula for `yDeriv g y j t = P_j(t, y(t)) / g_Y(t, y(t))^{2j}`. -/
private theorem hasDerivAt_implicitDeriv (g : ℤ[X][X]) {y : ℝ → ℝ} {T₀ : ℝ}
    (hgY_ne : ∀ s > T₀, evalReal (derivY g) s (y s) ≠ 0)
    (hy_deriv : ∀ s > T₀, HasDerivAt y (-evalReal (derivT g) s (y s) / evalReal (derivY g) s (y s)) s)
    (j : ℕ) {t : ℝ} (ht : T₀ < t) :
    HasDerivAt
      (fun s => evalReal (implicitDerivPoly g j) s (y s) / (evalReal (derivY g) s (y s)) ^ (2 * j))
      (evalReal (implicitDerivPoly g (j + 1)) t (y t) / (evalReal (derivY g) t (y t)) ^ (2 * (j + 1))) t := by
  set P := implicitDerivPoly g j
  set gY := derivY g
  set gT := derivT g
  set y' := -evalReal gT t (y t) / evalReal gY t (y t)
  have hgy0 : evalReal gY t (y t) ≠ 0 := hgY_ne t ht
  have hP := hasDerivAt_evalReal P (hy_deriv t ht)
  have hgY := hasDerivAt_evalReal gY (hy_deriv t ht)
  have hden := hgY.pow (2 * j)
  have hden0 : (evalReal gY t (y t)) ^ (2 * j) ≠ 0 := pow_ne_zero (2 * j) hgy0
  have hdiv := hP.div hden hden0
  convert hdiv using 1
  have hnum_eval : evalReal (implicitDerivPoly g (j + 1)) t (y t) =
      (evalReal (derivT P) t (y t) * evalReal gY t (y t) -
        evalReal (derivY P) t (y t) * evalReal gT t (y t)) * evalReal gY t (y t) -
      ((2 * j : ℕ) : ℝ) * evalReal P t (y t) *
        (evalReal (derivT gY) t (y t) * evalReal gY t (y t) -
          evalReal (derivY gY) t (y t) * evalReal gT t (y t)) := by
    simp only [implicitDerivPoly, P, gY, gT, evalReal_sub, evalReal_mul, evalReal_C,
      evalRealPoly, Polynomial.map_C, Polynomial.eval_C]
    have hcast : (Int.castRingHom ℝ) ((2 * j : ℕ) : ℤ) = ((2 * j : ℕ) : ℝ) := by
      simp only [eq_intCast, Int.cast_natCast]
    rw [hcast]
  rw [hnum_eval]
  simp only [Pi.pow_apply]
  field_simp [hgy0, hden0]
  cases j with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.cast_zero, zero_mul, sub_zero, mul_one,
      Nat.zero_add]
    ring
  | succ m =>
    have hexp1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hexp2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hexp3 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
    rw [hexp1, hexp3, pow_add, pow_two]
    conv_rhs => rw [hexp2, pow_succ]
    conv_lhs => rw [hexp2, pow_succ]
    ring

/-! ### 4.2 Polynomial growth, Cauchy root bound, and Bézout nonvanishing for large `t` -/

/-- Every integer polynomial `p ∈ ℤ[T]` satisfies `|p(t)| ≤ C * t ^ deg(p)` for all `t ≥ 1`. -/
private theorem exists_evalRealPoly_abs_le (p : ℤ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |evalRealPoly p t| ≤ C * t ^ p.natDegree := by
  let C : ℝ := ∑ k ∈ p.support, |(p.coeff k : ℝ)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, fun t ht => ?_⟩
  have h1 : evalRealPoly p t = ∑ k ∈ p.support, (p.coeff k : ℝ) * t ^ k := by
    unfold evalRealPoly
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hsub : (p.map (Int.castRingHom ℝ)).support = p.support :=
      Polynomial.support_map_of_injective p Int.cast_injective
    rw [hsub]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coeff_map]
    rfl
  rw [h1, Finset.sum_mul]
  calc |∑ k ∈ p.support, (p.coeff k : ℝ) * t ^ k|
      ≤ ∑ k ∈ p.support, |(p.coeff k : ℝ) * t ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ p.support, |(p.coeff k : ℝ)| * t ^ p.natDegree := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_pow, abs_of_nonneg (le_trans zero_le_one ht)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp k hk)

/-- Any nonzero `p ∈ ℤ[T]` has no real roots above some threshold `T ≥ 1`. -/
private theorem exists_large_nonvanishing (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T < t → evalRealPoly p t ≠ 0 := by
  classical
  let pR : ℝ[X] := p.map (Int.castRingHom ℝ)
  have hpR : pR ≠ 0 := fun h0 => by
    change p.map (Int.castRingHom ℝ) = 0 at h0
    exact hp (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      (by rw [h0, Polynomial.map_zero]))
  let S : Finset ℝ := pR.roots.toFinset
  by_cases hS : S.Nonempty
  · refine ⟨max 1 (S.max' hS), le_max_left _ _, fun t ht h0 => ?_⟩
    have hmem : t ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR).mpr h0)
    exact not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) ht) (Finset.le_max' S t hmem)
  · refine ⟨1, le_refl 1, fun t _ h0 => ?_⟩
    have hmem : t ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR).mpr h0)
    exact hS ⟨t, hmem⟩

/-- Cauchy's root bound for a monic polynomial `g ∈ ℤ[T][Y]` of degree `d ≥ 1`:
for all `t ≥ 1` and every real root `y` of `g(t, Y)`, `|y| ≤ C₀ * t ^ M` where
`M = max_{k < d} deg_T(g_k)`. -/
private theorem exists_root_poly_bound (g : ℤ[X][X]) (hg_monic : g.Monic) (hd : 1 ≤ g.natDegree) :
    let M : ℕ := (Finset.range g.natDegree).sup (fun k => (g.coeff k).natDegree)
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ t y : ℝ, 1 ≤ t → evalReal g t y = 0 → |y| ≤ C₀ * t ^ M := by
  let d := g.natDegree
  let M : ℕ := (Finset.range d).sup (fun k => (g.coeff k).natDegree)
  have hC_ex : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 1 ≤ t → |evalRealPoly (g.coeff k.1) t| ≤ C * t ^ (g.coeff k.1).natDegree :=
    fun k => exists_evalRealPoly_abs_le (g.coeff k.1)
  choose C hC_nn hC_le using hC_ex
  let C₀ : ℝ := 1 + ∑ k : Fin d, C k
  have hC₀_ge : 1 ≤ C₀ := by
    have : 0 ≤ ∑ k : Fin d, C k := Finset.sum_nonneg fun k _ => hC_nn k
    linarith
  refine ⟨C₀, hC₀_ge, fun t y ht hroot => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htM_ge : 1 ≤ t ^ M := one_le_pow₀ ht
  by_cases hy1 : |y| ≤ 1
  · calc |y| ≤ 1 := hy1
      _ = 1 * 1 := by ring
      _ ≤ C₀ * t ^ M := mul_le_mul hC₀_ge htM_ge zero_le_one (le_trans zero_le_one hC₀_ge)
  · push Not at hy1
    have hy_pos : 0 < |y| := lt_trans zero_lt_one hy1
    -- From `g(t, y) = y^d + ∑_{k < d} a_k(t) y^k = 0`, isolate `y^d`.
    have hsplit : y ^ d = - ∑ k ∈ Finset.range d, evalRealPoly (g.coeff k) t * y ^ k := by
      have heval : evalReal g t y =
          y ^ d + ∑ k ∈ Finset.range d, evalRealPoly (g.coeff k) t * y ^ k := by
        unfold evalReal
        rw [Polynomial.eval_eq_sum_range, specReal_natDegree hg_monic t, Finset.sum_range_succ,
          add_comm]
        congr 1
        · have hlc : (specReal g t).coeff d = 1 := by
            dsimp only [d]
            rw [← specReal_natDegree hg_monic t]
            exact (specReal_monic hg_monic t).coeff_natDegree
          rw [hlc, one_mul]
        · apply Finset.sum_congr rfl
          intro k _
          rw [specReal, Polynomial.coeff_map, evalIntToReal_apply]
      linarith
    have habs_pow : |y| ^ d ≤ (∑ k : Fin d, C k) * t ^ M * |y| ^ (d - 1) := by
      calc |y| ^ d = |y ^ d| := (abs_pow y d).symm
        _ = |∑ k ∈ Finset.range d, evalRealPoly (g.coeff k) t * y ^ k| := by
            rw [hsplit, abs_neg]
        _ ≤ ∑ k ∈ Finset.range d, |evalRealPoly (g.coeff k) t * y ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin d, |evalRealPoly (g.coeff k.1) t * y ^ k.1| :=
            (Fin.sum_univ_eq_sum_range (fun k => |evalRealPoly (g.coeff k) t * y ^ k|) d).symm
        _ ≤ ∑ k : Fin d, (C k * t ^ M) * |y| ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul, abs_pow]
            have hdeg_le : (g.coeff k.1).natDegree ≤ M :=
              Finset.le_sup (f := fun j => (g.coeff j).natDegree) (Finset.mem_range.mpr k.2)
            have hcoeff : |evalRealPoly (g.coeff k.1) t| ≤ C k * t ^ M :=
              (hC_le k t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hdeg_le) (hC_nn k))
            have hpow : |y| ^ k.1 ≤ |y| ^ (d - 1) :=
              pow_le_pow_right₀ (le_of_lt hy1) (by omega)
            exact mul_le_mul hcoeff hpow (pow_nonneg (abs_nonneg y) _)
              (mul_nonneg (hC_nn k) (pow_nonneg (le_of_lt ht_pos) M))
        _ = (∑ k : Fin d, C k) * t ^ M * |y| ^ (d - 1) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hpow_split : |y| ^ d = |y| * |y| ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [hpow_split] at habs_pow
    have hyle : |y| ≤ (∑ k : Fin d, C k) * t ^ M :=
      le_of_mul_le_mul_right habs_pow (pow_pos hy_pos (d - 1))
    calc |y| ≤ (∑ k : Fin d, C k) * t ^ M := hyle
      _ ≤ C₀ * t ^ M := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt ht_pos) M)
          dsimp only [C₀]; linarith

/-- Clearing denominators of a polynomial `Q ∈ (RatFunc ℚ)[X]` produces a nonzero `c ∈ ℤ[T]`
and `Q' ∈ ℤ[T][X]` with `C c * Q = Q'`. -/
private theorem exists_intPoly_scale_poly (Q : (RatFunc ℚ)[X]) :
    ∃ (c : ℤ[X]) (Q' : ℤ[X][X]),
      c ≠ 0 ∧ Polynomial.C (intPolyToRatFunc c) * Q = toRatFuncPoly Q' := by
  let n : ℕ := Q.natDegree + 1
  obtain ⟨c, a, hc_ne, hca⟩ := exists_common_denom_intPoly (fun k : Fin n => Q.coeff k.1)
  let Q' : ℤ[X][X] := ∑ k : Fin n, Polynomial.monomial k.1 (a k)
  refine ⟨c, Q', hc_ne, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, toRatFuncPoly, Polynomial.coeff_map]
  dsimp only [Q']
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · rw [Polynomial.coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact hca ⟨k, hk⟩
    · intro b _ hb
      have hne : b.1 ≠ k := fun h => hb (Fin.ext h)
      rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · intro h; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) h
  · have hgt : Q.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, Finset.sum_eq_zero, map_zero]
    intro b _
    have hne : b.1 ≠ k := by omega
    rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- **Bézout / divisibility dichotomy for large `t`**: if `g ∈ ℤ[T][Y]` is monic and irreducible
over `ℚ(T)`, then for ANY `P ∈ ℤ[T][Y]`, there is a threshold `T ≥ 1` such that on `(T, ∞)`
either `P(t, y) = 0` at every root of `g(t, ·)`, or `P(t, y) ≠ 0` at every root of `g(t, ·)`. -/
private theorem exists_bezout_dichotomy (g P : ℤ[X][X]) (hg_irr : Irreducible (toRatFuncPoly g)) :
    ∃ T : ℝ, 1 ≤ T ∧
      ((∀ t y : ℝ, T < t → evalReal g t y = 0 → evalReal P t y = 0) ∨
       (∀ t y : ℝ, T < t → evalReal g t y = 0 → evalReal P t y ≠ 0)) := by
  by_cases hdvd : toRatFuncPoly g ∣ toRatFuncPoly P
  · obtain ⟨Q, hQ⟩ := hdvd
    obtain ⟨c, Q', hc_ne, hcQ⟩ := exists_intPoly_scale_poly Q
    have heq : Polynomial.C c * P = g * Q' := by
      apply toRatFuncPoly_injective
      unfold toRatFuncPoly
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul]
      change Polynomial.C (intPolyToRatFunc c) * toRatFuncPoly P =
        toRatFuncPoly g * toRatFuncPoly Q'
      rw [hQ, ← mul_assoc, mul_comm (Polynomial.C (intPolyToRatFunc c)) (toRatFuncPoly g),
        mul_assoc, hcQ]
    obtain ⟨T, hT1, hc_nz⟩ := exists_large_nonvanishing c hc_ne
    refine ⟨T, hT1, Or.inl fun t y ht hg0 => ?_⟩
    have h1 := congrArg (fun F => evalReal F t y) heq
    rw [evalReal_mul, evalReal_C, evalReal_mul, hg0, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hc_nz t ht)
  · have hcop : IsCoprime (toRatFuncPoly g) (toRatFuncPoly P) :=
      (hg_irr.coprime_iff_not_dvd).mpr hdvd
    obtain ⟨U, V, hUV⟩ := hcop
    obtain ⟨c₁, U', hc₁, hU'⟩ := exists_intPoly_scale_poly U
    obtain ⟨c₂, V', hc₂, hV'⟩ := exists_intPoly_scale_poly V
    let c : ℤ[X] := c₁ * c₂
    have hc_ne : c ≠ 0 := mul_ne_zero hc₁ hc₂
    have heq : Polynomial.C c₂ * U' * g + Polynomial.C c₁ * V' * P = Polynomial.C c := by
      apply toRatFuncPoly_injective
      unfold toRatFuncPoly
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
      change Polynomial.C (intPolyToRatFunc c₂) * toRatFuncPoly U' * toRatFuncPoly g +
        Polynomial.C (intPolyToRatFunc c₁) * toRatFuncPoly V' * toRatFuncPoly P =
        Polynomial.C (intPolyToRatFunc (c₁ * c₂))
      rw [← hU', ← hV', map_mul, Polynomial.C_mul]
      calc Polynomial.C (intPolyToRatFunc c₂) * (Polynomial.C (intPolyToRatFunc c₁) * U) *
            toRatFuncPoly g +
            Polynomial.C (intPolyToRatFunc c₁) * (Polynomial.C (intPolyToRatFunc c₂) * V) *
              toRatFuncPoly P
          = Polynomial.C (intPolyToRatFunc c₁) * Polynomial.C (intPolyToRatFunc c₂) *
              (U * toRatFuncPoly g + V * toRatFuncPoly P) := by ring
        _ = Polynomial.C (intPolyToRatFunc c₁) * Polynomial.C (intPolyToRatFunc c₂) := by
            rw [hUV, mul_one]
    obtain ⟨T, hT1, hc_nz⟩ := exists_large_nonvanishing c hc_ne
    refine ⟨T, hT1, Or.inr fun t y ht hg0 hP0 => ?_⟩
    have h1 := congrArg (fun F => evalReal F t y) heq
    simp only [evalReal_add, evalReal_mul, evalReal_C, hg0, mul_zero, hP0, add_zero] at h1
    exact hc_nz t ht h1.symm

/-- For monic `g ∈ ℤ[T][Y]` irreducible over `ℚ(T)`, there exists `T₀ ≥ 1` such that `g_Y(t, y) ≠ 0`
at every real root `y` of `g(t, ·)` for all `t > T₀`. -/
private theorem exists_simple_real_roots_threshold (g : ℤ[X][X])
    (hg_irr : Irreducible (toRatFuncPoly g)) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t y : ℝ, T₀ < t → evalReal g t y = 0 → evalReal (derivY g) t y ≠ 0 := by
  have hsep : (toRatFuncPoly g).Separable := hg_irr.separable
  have hcop : IsCoprime (toRatFuncPoly g) (toRatFuncPoly (derivY g)) := by
    have : toRatFuncPoly (derivY g) = Polynomial.derivative (toRatFuncPoly g) := by
      simp only [toRatFuncPoly, derivY, Polynomial.derivative_map]
    rw [this]
    exact hsep
  obtain ⟨U, V, hUV⟩ := hcop
  obtain ⟨c₁, U', hc₁, hU'⟩ := exists_intPoly_scale_poly U
  obtain ⟨c₂, V', hc₂, hV'⟩ := exists_intPoly_scale_poly V
  let c : ℤ[X] := c₁ * c₂
  have hc_ne : c ≠ 0 := mul_ne_zero hc₁ hc₂
  have heq : Polynomial.C c₂ * U' * g + Polynomial.C c₁ * V' * derivY g = Polynomial.C c := by
    apply toRatFuncPoly_injective
    unfold toRatFuncPoly
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
    change Polynomial.C (intPolyToRatFunc c₂) * toRatFuncPoly U' * toRatFuncPoly g +
      Polynomial.C (intPolyToRatFunc c₁) * toRatFuncPoly V' * toRatFuncPoly (derivY g) =
      Polynomial.C (intPolyToRatFunc (c₁ * c₂))
    rw [← hU', ← hV', map_mul, Polynomial.C_mul]
    calc Polynomial.C (intPolyToRatFunc c₂) * (Polynomial.C (intPolyToRatFunc c₁) * U) *
          toRatFuncPoly g +
          Polynomial.C (intPolyToRatFunc c₁) * (Polynomial.C (intPolyToRatFunc c₂) * V) *
            toRatFuncPoly (derivY g)
        = Polynomial.C (intPolyToRatFunc c₁) * Polynomial.C (intPolyToRatFunc c₂) *
            (U * toRatFuncPoly g + V * toRatFuncPoly (derivY g)) := by ring
      _ = Polynomial.C (intPolyToRatFunc c₁) * Polynomial.C (intPolyToRatFunc c₂) := by
          rw [hUV, mul_one]
  obtain ⟨T₀, hT₀, hc_nz⟩ := exists_large_nonvanishing c hc_ne
  refine ⟨T₀, hT₀, fun t y ht hg0 hgY0 => ?_⟩
  have h1 := congrArg (fun F => evalReal F t y) heq
  simp only [evalReal_add, evalReal_mul, evalReal_C, hg0, mul_zero, hgY0, add_zero] at h1
  exact hc_nz t ht h1.symm

/-! ### 4.3 Smooth real root branches on `(T₀, ∞)` -/

/-- Uniform modulus of continuity of `y ↦ evalReal P t y` on a bounded box `[-R, R]` as `t → t₀`. -/
private theorem exists_delta_evalReal_close (P : ℤ[X][X]) (t₀ R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t y : ℝ, |t - t₀| < δ → |y| ≤ R →
      |evalReal P t y - evalReal P t₀ y| < η := by
  let d := P.natDegree + 1
  have hcoeff_cont : ∀ k : Fin d, ContinuousAt (fun t => evalRealPoly (P.coeff k.1) t) t₀ :=
    fun k => (hasDerivAt_evalRealPoly (P.coeff k.1) t₀).continuousAt
  have hdelta : ∀ k : Fin d, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - t₀| < δ →
      |evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀| * R ^ k.1 < η / (d : ℝ) := by
    intro k
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hRk_pos : 0 < R ^ k.1 + 1 := by positivity
    have hε : 0 < η / ((d : ℝ) * (R ^ k.1 + 1)) := by positivity
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcoeff_cont k) _ hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 := hclose (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq] at h1
    have hle : R ^ k.1 < R ^ k.1 + 1 := lt_add_one _
    calc |evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀| * R ^ k.1
        ≤ |evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀| * (R ^ k.1 + 1) :=
          mul_le_mul_of_nonneg_left (le_of_lt hle) (abs_nonneg _)
      _ < (η / ((d : ℝ) * (R ^ k.1 + 1))) * (R ^ k.1 + 1) :=
          mul_lt_mul_of_pos_right h1 hRk_pos
      _ = η / (d : ℝ) := by field_simp [ne_of_gt hd_pos, ne_of_gt hRk_pos]
  choose δk hδk_pos hδk_bound using hdelta
  let δ : ℝ := (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ δk
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ => hδk_pos k
  refine ⟨δ, hδ_pos, fun t y ht hy => ?_⟩
  have hdiff : evalReal P t y - evalReal P t₀ y =
      ∑ k : Fin d, (evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀) * y ^ k.1 := by
    unfold evalReal
    have hdeg1 : (specReal P t).natDegree < d :=
      Nat.lt_succ_of_le Polynomial.natDegree_map_le
    have hdeg2 : (specReal P t₀).natDegree < d :=
      Nat.lt_succ_of_le Polynomial.natDegree_map_le
    rw [Polynomial.eval_eq_sum_range' hdeg1, Polynomial.eval_eq_sum_range' hdeg2,
      ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp only [specReal, Polynomial.coeff_map, evalIntToReal_apply]
    ring
  rw [hdiff]
  calc |∑ k : Fin d, (evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀) * y ^ k.1|
      ≤ ∑ k : Fin d, |(evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀) * y ^ k.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _k : Fin d, (η / (d : ℝ)) := by
        apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
        intro k _
        rw [abs_mul, abs_pow]
        have htk : |t - t₀| < δk k := lt_of_lt_of_le ht (Finset.inf'_le _ (Finset.mem_univ k))
        calc |evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀| * |y| ^ k.1
            ≤ |evalRealPoly (P.coeff k.1) t - evalRealPoly (P.coeff k.1) t₀| * R ^ k.1 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy k.1) (abs_nonneg _)
          _ < η / (d : ℝ) := hδk_bound k t htk
    _ = η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hd_ne]

/-- Local root-tracking lemma: around any `t₀ > T₀`, for any sufficiently small `ε > 0`, there is
`δ > 0` such that for every `t ∈ (t₀ - δ, t₀ + δ)`:
1. `specReal g t` has the exact same number of real roots as `specReal g t₀`;
2. each `i`-th sorted root of `specReal g t` lies within `ε` of the `i`-th sorted root of
   `specReal g t₀`. -/
private theorem local_root_tracking (g : ℤ[X][X]) (hg_monic : g.Monic) (hd : 1 ≤ g.natDegree)
    {T₀ : ℝ} (hT₀ : 1 ≤ T₀)
    (hgY_ne : ∀ t y : ℝ, T₀ < t → evalReal g t y = 0 → evalReal (derivY g) t y ≠ 0)
    {t₀ : ℝ} (ht₀ : T₀ < t₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t - t₀| < δ →
        ∃ hcard : (specReal g t).roots.toFinset.card = (specReal g t₀).roots.toFinset.card,
          ∀ i : Fin (specReal g t₀).roots.toFinset.card,
            |(specReal g t).roots.toFinset.orderEmbOfFin hcard i -
              (specReal g t₀).roots.toFinset.orderEmbOfFin rfl i| < ε₀ := by
  classical
  let S₀ : Finset ℝ := (specReal g t₀).roots.toFinset
  let r₀ : ℕ := S₀.card
  let y₀ : Fin r₀ ↪o ℝ := S₀.orderEmbOfFin rfl
  have hS₀_mem : ∀ y : ℝ, y ∈ S₀ ↔ evalReal g t₀ y = 0 := fun y => by
    simp only [S₀, Multiset.mem_toFinset, Polynomial.mem_roots (specReal_monic hg_monic t₀).ne_zero,
      Polynomial.IsRoot, evalReal]
  -- Uniform root bound `R` for all `t ∈ [t₀ - 1, t₀ + 1]` (keeping `t ≥ 1`).
  obtain ⟨C₀, hC₀_ge, hbound⟩ := exists_root_poly_bound g hg_monic hd
  let M := (Finset.range g.natDegree).sup (fun k => (g.coeff k).natDegree)
  let R : ℝ := C₀ * (t₀ + 1) ^ M + 1
  have hR_pos : 0 < R := by
    have : 0 < t₀ + 1 := by linarith
    positivity
  have hroots_in_R : ∀ t y : ℝ, 1 ≤ t → t ≤ t₀ + 1 → evalReal g t y = 0 → |y| < R := by
    intro t y ht1 htt hroot
    have hb := hbound t y ht1 hroot
    have hpow : t ^ M ≤ (t₀ + 1) ^ M := pow_le_pow_left₀ (by linarith) htt M
    have h1 : |y| ≤ C₀ * (t₀ + 1) ^ M :=
      hb.trans (mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one hC₀_ge))
    dsimp only [R]
    linarith
  -- Choose `ε > 0` smaller than `ε₀`, smaller than half the minimum gap between roots in `S₀`,
  -- small enough that `[y₀ i - ε, y₀ i + ε] ⊆ [-R, R]`, and such that `g_Y(t₀, ·)` has constant
  -- strict sign (with `|g_Y(t₀, y)| ≥ c_i > 0`) on `[y₀ i - ε, y₀ i + ε]`.
  have hroot_local : ∀ i : Fin r₀, ∃ (ε_i c_i : ℝ),
      0 < ε_i ∧ ε_i < ε₀ ∧ 0 < c_i ∧
      y₀ i - ε_i > -R ∧ y₀ i + ε_i < R ∧
      (∀ j : Fin r₀, j ≠ i → 2 * ε_i < |y₀ i - y₀ j|) ∧
      (∀ y ∈ Set.Icc (y₀ i - ε_i) (y₀ i + ε_i),
        (0 < evalReal (derivY g) t₀ (y₀ i) → c_i ≤ evalReal (derivY g) t₀ y) ∧
        (evalReal (derivY g) t₀ (y₀ i) < 0 → evalReal (derivY g) t₀ y ≤ -c_i)) := by
    intro i
    have hyi_root : evalReal g t₀ (y₀ i) = 0 := (hS₀_mem (y₀ i)).mp (Finset.orderEmbOfFin_mem _ rfl i)
    have hyi_ltR : |y₀ i| < R := hroots_in_R t₀ (y₀ i) (by linarith) (by linarith) hyi_root
    have hgYi_ne : evalReal (derivY g) t₀ (y₀ i) ≠ 0 := hgY_ne t₀ (y₀ i) ht₀ hyi_root
    let c_i : ℝ := |evalReal (derivY g) t₀ (y₀ i)| / 2
    have hc_pos : 0 < c_i := half_pos (abs_pos.mpr hgYi_ne)
    have hcont : ContinuousAt (fun y => evalReal (derivY g) t₀ y) (y₀ i) :=
      ((specReal (derivY g) t₀).hasDerivAt (y₀ i)).continuousAt
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hcont c_i hc_pos
    -- Minimum gap to other roots `j ≠ i`.
    let others : Finset (Fin r₀) := Finset.univ.erase i
    let gap : ℝ := if hne : others.Nonempty then
      (others.inf' hne fun j => |y₀ i - y₀ j|) / 3 else 1
    have hgap_pos : 0 < gap := by
      dsimp only [gap]
      split_ifs with hne
      · apply div_pos _ (by norm_num)
        rw [Finset.lt_inf'_iff]
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        exact abs_pos.mpr (sub_ne_zero.mpr (y₀.injective.ne hji.symm))
      · norm_num
    let ε_i : ℝ := min (min (ε₀ / 2) (η₁ / 2)) (min gap ((R - |y₀ i|) / 2))
    have hε_pos : 0 < ε_i := by
      dsimp only [ε_i]
      have hRgap : 0 < (R - |y₀ i|) / 2 := half_pos (sub_pos.mpr hyi_ltR)
      exact lt_min (lt_min (half_pos hε₀) (half_pos hη₁_pos)) (lt_min hgap_pos hRgap)
    refine ⟨ε_i, c_i, hε_pos, ?_, hc_pos, ?_, ?_, ?_, ?_⟩
    · have hle : ε_i ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · have hle : ε_i ≤ (R - |y₀ i|) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 := neg_abs_le (y₀ i)
      linarith
    · have hle : ε_i ≤ (R - |y₀ i|) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 := le_abs_self (y₀ i)
      linarith
    · intro j hji
      have hmem : j ∈ others := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hne : others.Nonempty := ⟨j, hmem⟩
      have hle : ε_i ≤ gap := le_trans (min_le_right _ _) (min_le_left _ _)
      have hgap_eq : gap = (others.inf' hne fun k => |y₀ i - y₀ k|) / 3 :=
        dite_eq_left_of_eq_true (eq_true hne)
      have hinf_le : others.inf' hne (fun k => |y₀ i - y₀ k|) ≤ |y₀ i - y₀ j| :=
        Finset.inf'_le _ hmem
      have hpos_dist : 0 < |y₀ i - y₀ j| := abs_pos.mpr (sub_ne_zero.mpr (y₀.injective.ne hji.symm))
      linarith
    · intro y hy
      have hdist : |y - y₀ i| < η₁ := by
        have hle : ε_i ≤ η₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        rw [abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      have hclose := hη₁ (by simpa [Real.dist_eq] using hdist)
      rw [Real.dist_eq] at hclose
      constructor
      · intro hpos
        have habs : |evalReal (derivY g) t₀ (y₀ i)| = evalReal (derivY g) t₀ (y₀ i) :=
          abs_of_pos hpos
        have h1 := (abs_lt.mp hclose).1
        dsimp only [c_i] at *
        linarith
      · intro hneg
        have habs : |evalReal (derivY g) t₀ (y₀ i)| = -evalReal (derivY g) t₀ (y₀ i) :=
          abs_of_neg hneg
        have h2 := (abs_lt.mp hclose).2
        dsimp only [c_i] at *
        linarith
  choose εi ci hεi_pos hεi_lt hci_pos hεi_lo hεi_hi hεi_gap hεi_sign using hroot_local
  -- Take a single `ε` and `cY` working for all `i : Fin r₀`.
  let ε : ℝ := if hne : (Finset.univ : Finset (Fin r₀)).Nonempty then
    Finset.univ.inf' hne εi else min (ε₀ / 2) 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff _).mpr fun i _ => hεi_pos i
    · exact lt_min (half_pos hε₀) zero_lt_one
  have hε_le : ∀ i : Fin r₀, ε ≤ εi i := fun i => by
    have hne : (Finset.univ : Finset (Fin r₀)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [ε]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hε_lt_ε₀ : ε < ε₀ := by
    by_cases hne : (Finset.univ : Finset (Fin r₀)).Nonempty
    · obtain ⟨i, _⟩ := hne
      exact lt_of_le_of_lt (hε_le i) (hεi_lt i)
    · dsimp only [ε]
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  let cY : ℝ := if hne : (Finset.univ : Finset (Fin r₀)).Nonempty then
    Finset.univ.inf' hne ci else 1
  have hcY_pos : 0 < cY := by
    dsimp only [cY]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff _).mpr fun i _ => hci_pos i
    · norm_num
  have hcY_le : ∀ i : Fin r₀, cY ≤ ci i := fun i => by
    have hne : (Finset.univ : Finset (Fin r₀)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [cY]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  -- Compact complement `K = [-R, R] \ ⋃_i (y₀ i - ε, y₀ i + ε)` where `|g(t₀, y)|` has a positive min.
  let U : Set ℝ := ⋃ i : Fin r₀, Set.Ioo (y₀ i - ε) (y₀ i + ε)
  let K : Set ℝ := Set.Icc (-R) R \ U
  have hK_compact : IsCompact K :=
    isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo)
  have hK_min : ∃ cK : ℝ, 0 < cK ∧ ∀ y ∈ K, cK ≤ |evalReal g t₀ y| := by
    by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun y => |evalReal g t₀ y|) K :=
        ((specReal g t₀).continuous.abs).continuousOn
      obtain ⟨y_min, hy_mem, hy_min⟩ := hK_compact.exists_isMinOn hKne hcont
      have hne0 : evalReal g t₀ y_min ≠ 0 := by
        intro h0
        have hmS : y_min ∈ S₀ := (hS₀_mem y_min).mpr h0
        obtain ⟨i, hi⟩ : ∃ i : Fin r₀, y₀ i = y_min := by
          have := Finset.range_orderEmbOfFin S₀ rfl
          have hmem_range : y_min ∈ Set.range y₀ := by rw [this]; exact hmS
          exact hmem_range
        apply hy_mem.2
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [hi]
        exact ⟨by linarith, by linarith⟩
      exact ⟨|evalReal g t₀ y_min|, abs_pos.mpr hne0, fun y hy => hy_min hy⟩
    · refine ⟨1, zero_lt_one, fun y hy => False.elim (hKne ⟨y, hy⟩)⟩
  obtain ⟨cK, hcK_pos, hcK_le⟩ := hK_min
  -- Endpoint sign preservation at `y₀ i ± ε` (note `y₀ i ± ε ∈ K`!).
  have hend_mem_K : ∀ i : Fin r₀, y₀ i - ε ∈ K ∧ y₀ i + ε ∈ K := by
    intro i
    have hle_i := hε_le i
    have hlo : -R ≤ y₀ i - ε := by linarith [hεi_lo i]
    have hhi : y₀ i + ε ≤ R := by linarith [hεi_hi i]
    have hnotU : ∀ x : ℝ, (x = y₀ i - ε ∨ x = y₀ i + ε) → x ∉ U := by
      intro x hx hmemU
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmemU
      by_cases hji : j = i
      · subst hji
        rcases hx with rfl | rfl
        · linarith [hj.1]
        · linarith [hj.2]
      · have hgap := hεi_gap i j hji
        have hle_j := hε_le j
        rcases hx with rfl | rfl
        · have h1 : |y₀ i - y₀ j| < 2 * ε := by
            rw [abs_lt]
            constructor <;> linarith [hj.1, hj.2]
          linarith
        · have h1 : |y₀ i - y₀ j| < 2 * ε := by
            rw [abs_lt]
            constructor <;> linarith [hj.1, hj.2]
          linarith
    exact ⟨⟨⟨hlo, by linarith⟩, hnotU _ (Or.inl rfl)⟩,
           ⟨⟨by linarith, hhi⟩, hnotU _ (Or.inr rfl)⟩⟩
  -- Choose `δ > 0` so that for `|t - t₀| < δ`:
  -- (a) `t > T₀` and `t ≤ t₀ + 1`;
  -- (b) `|g(t, y) - g(t₀, y)| < cK / 2` on `[-R, R]`;
  -- (c) `|g_Y(t, y) - g_Y(t₀, y)| < cY / 2` on `[-R, R]`.
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_evalReal_close g t₀ R (cK / 2) (le_of_lt hR_pos) (half_pos hcK_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_delta_evalReal_close (derivY g) t₀ R (cY / 2) (le_of_lt hR_pos) (half_pos hcY_pos)
  let δ : ℝ := min (min (t₀ - T₀) 1) (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr ht₀) zero_lt_one) (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  have ht_gt : T₀ < t := by
    have : |t - t₀| < t₀ - T₀ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith [(abs_lt.mp this).1]
  have ht_le : t ≤ t₀ + 1 := by
    have : |t - t₀| < 1 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith [(abs_lt.mp this).2]
  have ht_δ₁ : |t - t₀| < δ₁ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_δ₂ : |t - t₀| < δ₂ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  -- No roots of `g(t, ·)` in `K` or outside `(-R, R)`.
  have hno_root_K : ∀ y ∈ K, evalReal g t y ≠ 0 := by
    intro y hy h0
    have hyR : |y| ≤ R := abs_le.mpr hy.1
    have hclose := hδ₁ t y ht_δ₁ hyR
    have hmin := hcK_le y hy
    rw [h0, zero_sub, abs_neg] at hclose
    linarith
  -- Inside each interval `[y₀ i - ε, y₀ i + ε]`, `g(t, ·)` is strictly monotone and changes sign,
  -- hence has a unique root `yt i ∈ (y₀ i - ε, y₀ i + ε)`.
  have hex_unique : ∀ i : Fin r₀,
      ∃! y : ℝ, y ∈ Set.Ioo (y₀ i - ε) (y₀ i + ε) ∧ evalReal g t y = 0 := by
    intro i
    have hle_i := hε_le i
    have hsub_i : Set.Icc (y₀ i - ε) (y₀ i + ε) ⊆ Set.Icc (y₀ i - εi i) (y₀ i + εi i) :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub_R : ∀ y ∈ Set.Icc (y₀ i - ε) (y₀ i + ε), |y| ≤ R := fun y hy =>
      abs_le.mpr ⟨by linarith [hy.1, hεi_lo i], by linarith [hy.2, hεi_hi i]⟩
    have hyi_root : evalReal g t₀ (y₀ i) = 0 :=
      (hS₀_mem (y₀ i)).mp (Finset.orderEmbOfFin_mem _ rfl i)
    have hgYi_ne : evalReal (derivY g) t₀ (y₀ i) ≠ 0 := hgY_ne t₀ (y₀ i) ht₀ hyi_root
    have hderiv_g : ∀ s y : ℝ, HasDerivAt (fun x => evalReal g s x) (evalReal (derivY g) s y) y :=
      fun s y => by
        change HasDerivAt (fun x => (specReal g s).eval x) ((specReal (derivY g) s).eval y) y
        rw [specReal_derivY]
        exact (specReal g s).hasDerivAt y
    have hlo_le : y₀ i - ε ≤ y₀ i + ε := by linarith
    rcases lt_or_gt_of_ne hgYi_ne with hneg | hpos
    · -- `g_Y(t₀, y₀ i) < 0`: both `g(t₀, ·)` and `g(t, ·)` are strictly decreasing on `[y₀ i - ε, y₀ i + ε]`.
      have hanti₀ : StrictAntiOn (fun x => evalReal g t₀ x) (Set.Icc (y₀ i - ε) (y₀ i + ε)) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
          ((specReal g t₀).continuous.continuousOn)
          (fun x _ => (hderiv_g t₀ x).hasDerivWithinAt) ?_
        intro x hx
        have h1 := ((hεi_sign i x (hsub_i (interior_subset hx))).2 hneg)
        linarith [hci_pos i]
      have hanti : StrictAntiOn (fun x => evalReal g t x) (Set.Icc (y₀ i - ε) (y₀ i + ε)) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
          ((specReal g t).continuous.continuousOn)
          (fun x _ => (hderiv_g t x).hasDerivWithinAt) ?_
        intro x hx
        have hxI : x ∈ Set.Icc (y₀ i - ε) (y₀ i + ε) := interior_subset hx
        have h1 := ((hεi_sign i x (hsub_i hxI)).2 hneg)
        have h2 := hδ₂ t x ht_δ₂ (hsub_R x hxI)
        have h3 := hcY_le i
        linarith [(abs_lt.mp h2).2]
      have hleft₀ : 0 < evalReal g t₀ (y₀ i - ε) := by
        rw [← hyi_root]
        exact hanti₀ ⟨le_refl _, hlo_le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hright₀ : evalReal g t₀ (y₀ i + ε) < 0 := by
        rw [← hyi_root]
        exact hanti₀ ⟨by linarith, by linarith⟩ ⟨hlo_le, le_refl _⟩ (by linarith)
      have hleft : 0 < evalReal g t (y₀ i - ε) := by
        have hmin := hcK_le _ (hend_mem_K i).1
        rw [abs_of_pos hleft₀] at hmin
        have hcl := hδ₁ t (y₀ i - ε) ht_δ₁ (hsub_R _ ⟨le_refl _, hlo_le⟩)
        linarith [(abs_lt.mp hcl).1]
      have hright : evalReal g t (y₀ i + ε) < 0 := by
        have hmin := hcK_le _ (hend_mem_K i).2
        rw [abs_of_neg hright₀] at hmin
        have hcl := hδ₁ t (y₀ i + ε) ht_δ₁ (hsub_R _ ⟨hlo_le, le_refl _⟩)
        linarith [(abs_lt.mp hcl).2]
      have hivt := intermediate_value_Icc' hlo_le ((specReal g t).continuous.continuousOn)
        (⟨le_of_lt hright, le_of_lt hleft⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      obtain ⟨y, hyIcc, hy0⟩ := hivt
      change evalReal g t y = 0 at hy0
      have hyIoo : y ∈ Set.Ioo (y₀ i - ε) (y₀ i + ε) := by
        refine ⟨lt_of_le_of_ne hyIcc.1 ?_, lt_of_le_of_ne hyIcc.2 ?_⟩
        · rintro rfl; linarith
        · rintro rfl; linarith
      refine ⟨y, ⟨hyIoo, hy0⟩, fun y' ⟨hy'Ioo, hy'0⟩ => ?_⟩
      exact hanti.injOn (Set.Ioo_subset_Icc_self hy'Ioo) hyIcc (hy'0.trans hy0.symm)
    · -- `g_Y(t₀, y₀ i) > 0`: both `g(t₀, ·)` and `g(t, ·)` are strictly increasing on `[y₀ i - ε, y₀ i + ε]`.
      have hmono₀ : StrictMonoOn (fun x => evalReal g t₀ x) (Set.Icc (y₀ i - ε) (y₀ i + ε)) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
          ((specReal g t₀).continuous.continuousOn)
          (fun x _ => (hderiv_g t₀ x).hasDerivWithinAt) ?_
        intro x hx
        have h1 := ((hεi_sign i x (hsub_i (interior_subset hx))).1 hpos)
        linarith [hci_pos i]
      have hmono : StrictMonoOn (fun x => evalReal g t x) (Set.Icc (y₀ i - ε) (y₀ i + ε)) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
          ((specReal g t).continuous.continuousOn)
          (fun x _ => (hderiv_g t x).hasDerivWithinAt) ?_
        intro x hx
        have hxI : x ∈ Set.Icc (y₀ i - ε) (y₀ i + ε) := interior_subset hx
        have h1 := ((hεi_sign i x (hsub_i hxI)).1 hpos)
        have h2 := hδ₂ t x ht_δ₂ (hsub_R x hxI)
        have h3 := hcY_le i
        linarith [(abs_lt.mp h2).1]
      have hleft₀ : evalReal g t₀ (y₀ i - ε) < 0 := by
        rw [← hyi_root]
        exact hmono₀ ⟨le_refl _, hlo_le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hright₀ : 0 < evalReal g t₀ (y₀ i + ε) := by
        rw [← hyi_root]
        exact hmono₀ ⟨by linarith, by linarith⟩ ⟨hlo_le, le_refl _⟩ (by linarith)
      have hleft : evalReal g t (y₀ i - ε) < 0 := by
        have hmin := hcK_le _ (hend_mem_K i).1
        rw [abs_of_neg hleft₀] at hmin
        have hcl := hδ₁ t (y₀ i - ε) ht_δ₁ (hsub_R _ ⟨le_refl _, hlo_le⟩)
        linarith [(abs_lt.mp hcl).2]
      have hright : 0 < evalReal g t (y₀ i + ε) := by
        have hmin := hcK_le _ (hend_mem_K i).2
        rw [abs_of_pos hright₀] at hmin
        have hcl := hδ₁ t (y₀ i + ε) ht_δ₁ (hsub_R _ ⟨hlo_le, le_refl _⟩)
        linarith [(abs_lt.mp hcl).1]
      have hivt := intermediate_value_Icc hlo_le ((specReal g t).continuous.continuousOn)
        (⟨le_of_lt hleft, le_of_lt hright⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      obtain ⟨y, hyIcc, hy0⟩ := hivt
      change evalReal g t y = 0 at hy0
      have hyIoo : y ∈ Set.Ioo (y₀ i - ε) (y₀ i + ε) := by
        refine ⟨lt_of_le_of_ne hyIcc.1 ?_, lt_of_le_of_ne hyIcc.2 ?_⟩
        · rintro rfl; linarith
        · rintro rfl; linarith
      refine ⟨y, ⟨hyIoo, hy0⟩, fun y' ⟨hy'Ioo, hy'0⟩ => ?_⟩
      exact hmono.injOn (Set.Ioo_subset_Icc_self hy'Ioo) hyIcc (hy'0.trans hy0.symm)
  choose yt hyt_spec hyt_uniq using hex_unique
  -- `yt : Fin r₀ → ℝ` is strictly increasing and its image is EXACTLY `(specReal g t).roots.toFinset`!
  have hyt_strict : StrictMono yt := by
    intro i j hij
    have hlt₀ : y₀ i < y₀ j := y₀.strictMono hij
    have hgap := hεi_gap i j (ne_of_gt hij)
    have hdist : y₀ j - y₀ i = |y₀ i - y₀ j| := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt₀)]
    have hle_i := hε_le i
    have h1 := (hyt_spec i).1.2
    have h2 := (hyt_spec j).1.1
    linarith
  let St : Finset ℝ := (specReal g t).roots.toFinset
  have hSt_mem : ∀ y : ℝ, y ∈ St ↔ evalReal g t y = 0 := fun y => by
    simp only [St, Multiset.mem_toFinset, Polynomial.mem_roots (specReal_monic hg_monic t).ne_zero,
      Polynomial.IsRoot, evalReal]
  have hSt_eq : St = Finset.univ.image yt := by
    ext y
    rw [hSt_mem, Finset.mem_image]
    constructor
    · intro hroot
      have hyR : |y| < R := hroots_in_R t y (by linarith) ht_le hroot
      have hyU : y ∈ U := by
        by_contra hnotU
        exact hno_root_K y ⟨abs_le.mp (le_of_lt hyR), hnotU⟩ hroot
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyU
      exact ⟨i, Finset.mem_univ i, (hyt_uniq i y ⟨hi, hroot⟩).symm⟩
    · rintro ⟨i, -, rfl⟩
      exact (hyt_spec i).2
  have hcard : St.card = r₀ := by
    rw [hSt_eq, Finset.card_image_of_injective _ hyt_strict.injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hcard, fun i => ?_⟩
  have hemb_eq : St.orderEmbOfFin hcard i = yt i := by
    have huniq := Finset.orderEmbOfFin_unique hcard
      (f := yt) (fun j => (hSt_mem (yt j)).mpr (hyt_spec j).2) hyt_strict
    exact congrArg (fun f => f i) huniq.symm
  rw [hemb_eq]
  have h1 := (hyt_spec i).1
  have habs : |yt i - y₀ i| < ε := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  exact lt_trans habs hε_lt_ε₀

/-- **Smooth real root branches on `(T₀, ∞)`**: for monic `g ∈ ℤ[T][Y]` of degree `≥ 1` having no
repeated real roots on `(T₀, ∞)` (`T₀ ≥ 1`), there exist a constant `r₀ : ℕ` and functions
`y : Fin r₀ → ℝ → ℝ` such that for every `t > T₀`:
1. every real root of `g(t, ·)` equals `y i t` for some `i : Fin r₀`;
2. `evalReal g t (y i t) = 0` for every `i`;
3. `HasDerivAt (y i) (-evalReal (derivT g) t (y i t) / evalReal (derivY g) t (y i t)) t`. -/
private theorem exists_smooth_real_branches (g : ℤ[X][X]) (hg_monic : g.Monic)
    (hd : 1 ≤ g.natDegree) {T₀ : ℝ} (hT₀ : 1 ≤ T₀)
    (hgY_ne : ∀ t y : ℝ, T₀ < t → evalReal g t y = 0 → evalReal (derivY g) t y ≠ 0) :
    ∃ (r₀ : ℕ) (y : Fin r₀ → ℝ → ℝ),
      (∀ i t, T₀ < t → evalReal g t (y i t) = 0) ∧
      (∀ t z, T₀ < t → evalReal g t z = 0 → ∃ i : Fin r₀, y i t = z) ∧
      (∀ i t, T₀ < t →
        HasDerivAt (y i) (-evalReal (derivT g) t (y i t) / evalReal (derivY g) t (y i t)) t) := by
  classical
  -- Step 1: The number of real roots is locally constant on the connected set `Set.Ioi T₀`,
  -- hence constant (`= r₀`).
  let countFn : Set.Ioi T₀ → ℕ := fun t => (specReal g t.1).roots.toFinset.card
  have hlc : IsLocallyConstant countFn := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ_pos, htrack⟩ := local_root_tracking g hg_monic hd hT₀ hgY_ne ht₀ zero_lt_one
    have hopen : IsOpen {t : Set.Ioi T₀ | |t.1 - t₀| < δ} :=
      (isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const)
    have hmem : (⟨t₀, ht₀⟩ : Set.Ioi T₀) ∈ {t : Set.Ioi T₀ | |t.1 - t₀| < δ} := by
      simp [hδ_pos]
    filter_upwards [hopen.mem_nhds hmem] with t ht
    exact (htrack t.1 ht).choose
  haveI : PreconnectedSpace (Set.Ioi T₀) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  let tStar : Set.Ioi T₀ := ⟨T₀ + 1, Set.mem_Ioi.mpr (by linarith)⟩
  let r₀ : ℕ := countFn tStar
  have hcard_const : ∀ t : ℝ, T₀ < t → (specReal g t).roots.toFinset.card = r₀ :=
    fun t ht => hlc.eq_const tStar |> fun h => by
      have := congrArg (fun f => f ⟨t, ht⟩) h
      exact this
  -- Step 2: Define the `i`-th branch `y i t` as the `i`-th sorted root of `specReal g t`.
  let y : Fin r₀ → ℝ → ℝ := fun i t =>
    if ht : T₀ < t then (specReal g t).roots.toFinset.orderEmbOfFin (hcard_const t ht) i else 0
  have hy_root : ∀ i t, T₀ < t → evalReal g t (y i t) = 0 := by
    intro i t ht
    dsimp only [y]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hmem := Finset.orderEmbOfFin_mem (specReal g t).roots.toFinset (hcard_const t ht) i
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (specReal_monic hg_monic t).ne_zero] at hmem
    exact hmem
  have hy_cover : ∀ t z, T₀ < t → evalReal g t z = 0 → ∃ i : Fin r₀, y i t = z := by
    intro t z ht h0
    have hmem : z ∈ (specReal g t).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (specReal_monic hg_monic t).ne_zero).mpr h0)
    have hrange := Finset.range_orderEmbOfFin (specReal g t).roots.toFinset (hcard_const t ht)
    have hmem' : z ∈ Set.range ((specReal g t).roots.toFinset.orderEmbOfFin (hcard_const t ht)) := by
      rw [hrange]; exact hmem
    obtain ⟨i, hi⟩ := hmem'
    refine ⟨i, ?_⟩
    dsimp only [y]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact hi
  -- Step 3: Continuity of `y i` at every `t₀ > T₀`.
  have hy_cont : ∀ i t₀, T₀ < t₀ → ContinuousAt (y i) t₀ := by
    intro i t₀ ht₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, htrack⟩ := local_root_tracking g hg_monic hd hT₀ hgY_ne ht₀ hε
    let δ' : ℝ := min δ (t₀ - T₀)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (sub_pos.mpr ht₀)
    refine ⟨δ', hδ'_pos, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have ht_δ : |t - t₀| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_gt : T₀ < t := by
      have : |t - t₀| < t₀ - T₀ := lt_of_lt_of_le ht (min_le_right _ _)
      linarith [(abs_lt.mp this).1]
    obtain ⟨hcard_eq, hclose⟩ := htrack t ht_δ
    have h0 := hcard_const t₀ ht₀
    let i₀ : Fin (specReal g t₀).roots.toFinset.card := i.cast h0.symm
    have hbound := hclose i₀
    dsimp only [y]
    rw [dite_eq_left_of_eq_true (eq_true ht_gt), dite_eq_left_of_eq_true (eq_true ht₀)]
    have heq1 : (specReal g t).roots.toFinset.orderEmbOfFin (hcard_const t ht_gt) i =
        (specReal g t).roots.toFinset.orderEmbOfFin hcard_eq i₀ := by
      have := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := (specReal g t).roots.toFinset)
        (h := hcard_const t ht_gt) (h' := hcard_eq) (i := i) (j := i₀)
      exact this.mpr rfl
    have heq2 : (specReal g t₀).roots.toFinset.orderEmbOfFin (hcard_const t₀ ht₀) i =
        (specReal g t₀).roots.toFinset.orderEmbOfFin rfl i₀ := by
      have := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := (specReal g t₀).roots.toFinset)
        (h := hcard_const t₀ ht₀) (h' := rfl) (i := i) (j := i₀)
      exact this.mpr rfl
    rw [heq1, heq2]
    exact hbound
  -- Step 4: Differentiability of `y i` at every `t₀ > T₀` via algebraic factorization of
  -- `0 = (g(t, y(t)) - g(t₀, y(t))) + (g(t₀, y(t)) - g(t₀, y(t₀)))`.
  refine ⟨r₀, y, hy_root, hy_cover, fun i t₀ ht₀ => ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  let y₀ : ℝ := y i t₀
  let d := g.natDegree + 1
  -- Quotient polynomial `Q(z) = (g(t₀, z) - g(t₀, y₀)) / (z - y₀)` satisfying `Q(y₀) = g_Y(t₀, y₀)`.
  let Q : ℝ → ℝ := fun z =>
    ∑ k : Fin d, evalRealPoly (g.coeff k.1) t₀ *
      (∑ m ∈ Finset.range k.1, z ^ m * y₀ ^ (k.1 - 1 - m))
  have hQ_fac : ∀ z : ℝ, evalReal g t₀ z - evalReal g t₀ y₀ = (z - y₀) * Q z := by
    intro z
    have hdeg : (specReal g t₀).natDegree < d := Nat.lt_succ_of_le Polynomial.natDegree_map_le
    unfold evalReal
    rw [Polynomial.eval_eq_sum_range' hdeg, Polynomial.eval_eq_sum_range' hdeg,
      ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    dsimp only [Q]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [specReal, Polynomial.coeff_map, evalIntToReal_apply]
    have hgeom : (z - y₀) * (∑ m ∈ Finset.range k.1, z ^ m * y₀ ^ (k.1 - 1 - m)) =
        z ^ k.1 - y₀ ^ k.1 := by
      cases hk : k.1 with
      | zero => simp
      | succ n =>
        rw [mul_comm]
        simpa only [Nat.add_sub_cancel] using geom_sum₂_mul z y₀ (n + 1)
    calc evalRealPoly (g.coeff k.1) t₀ * z ^ k.1 - evalRealPoly (g.coeff k.1) t₀ * y₀ ^ k.1
        = evalRealPoly (g.coeff k.1) t₀ * (z ^ k.1 - y₀ ^ k.1) := by ring
      _ = evalRealPoly (g.coeff k.1) t₀ *
            ((z - y₀) * ∑ m ∈ Finset.range k.1, z ^ m * y₀ ^ (k.1 - 1 - m)) := by rw [hgeom]
      _ = (z - y₀) * (evalRealPoly (g.coeff k.1) t₀ *
            ∑ m ∈ Finset.range k.1, z ^ m * y₀ ^ (k.1 - 1 - m)) := by ring
  have hQ_at_y₀ : Q y₀ = evalReal (derivY g) t₀ y₀ := by
    have h1 : Q y₀ = ∑ k : Fin d, evalRealPoly (g.coeff k.1) t₀ * ((k.1 : ℝ) * y₀ ^ (k.1 - 1)) := by
      dsimp only [Q]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      cases hk : k.1 with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have hterm : ∀ m ∈ Finset.range (n + 1), y₀ ^ m * y₀ ^ (n - m) = y₀ ^ n := by
          intro m hm
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [← pow_add, Nat.add_sub_cancel' hmn]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1]
    have hdeg : (specReal g t₀).natDegree < d := Nat.lt_succ_of_le Polynomial.natDegree_map_le
    have hderiv_sum : evalReal (derivY g) t₀ y₀ =
        ∑ k : Fin d, evalRealPoly (g.coeff k.1) t₀ * ((k.1 : ℝ) * y₀ ^ (k.1 - 1)) := by
      have hspec : specReal g t₀ =
          ∑ k : Fin d, Polynomial.monomial k.1 (evalRealPoly (g.coeff k.1) t₀) := by
        rw [Polynomial.as_sum_range' (specReal g t₀) d hdeg, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k _
        simp only [specReal, Polynomial.coeff_map, evalIntToReal_apply]
      unfold evalReal
      rw [specReal_derivY, hspec, map_sum, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    exact hderiv_sum.symm
  have hQ_cont : Continuous Q := by
    unfold Q
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_finsetSum _ fun m _ =>
        (continuous_pow m).mul continuous_const)
  have hQ_tendsto : Filter.Tendsto (fun t => Q (y i t)) (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (evalReal (derivY g) t₀ y₀)) := by
    rw [← hQ_at_y₀]
    exact (hQ_cont.continuousAt.comp (hy_cont i t₀ ht₀)).tendsto.mono_left nhdsWithin_le_nhds
  -- Limit of `(g(t, y(t)) - g(t₀, y(t))) / (t - t₀)` as `t → t₀` is `g_T(t₀, y₀)`.
  let A : ℝ → ℝ := fun t =>
    ∑ k : Fin d, slope (fun s => evalRealPoly (g.coeff k.1) s) t₀ t * (y i t) ^ k.1
  have hA_tendsto : Filter.Tendsto A (nhdsWithin t₀ {t₀}ᶜ) (nhds (evalReal (derivT g) t₀ y₀)) := by
    have hT_eq : evalReal (derivT g) t₀ y₀ =
        ∑ k : Fin d, evalRealPoly (Polynomial.derivative (g.coeff k.1)) t₀ * y₀ ^ k.1 := by
      have hdegT : (specReal (derivT g) t₀).natDegree < d := by
        refine Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans ?_)
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro m hm
        rw [derivT_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]
      unfold evalReal
      rw [Polynomial.eval_eq_sum_range' hdegT, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      simp only [specReal, Polynomial.coeff_map, evalIntToReal_apply, derivT_coeff]
    rw [hT_eq]
    apply tendsto_finsetSum
    intro k _
    have hs := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_evalRealPoly (g.coeff k.1) t₀))
    have hp : Filter.Tendsto (fun t => (y i t) ^ k.1) (nhdsWithin t₀ {t₀}ᶜ) (nhds (y₀ ^ k.1)) :=
      ((hy_cont i t₀ ht₀).pow k.1).tendsto.mono_left nhdsWithin_le_nhds
    exact hs.mul hp
  have hgY₀_ne : evalReal (derivY g) t₀ y₀ ≠ 0 := hgY_ne t₀ y₀ ht₀ (hy_root i t₀ ht₀)
  have hquot_tendsto : Filter.Tendsto (fun t => -A t / Q (y i t)) (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (-evalReal (derivT g) t₀ y₀ / evalReal (derivY g) t₀ y₀)) :=
    (hA_tendsto.neg).div hQ_tendsto hgY₀_ne
  -- Eventually in `𝓝[≠] t₀`, `t > T₀` and `Q (y i t) ≠ 0`, and `slope (y i) t₀ t = -A t / Q (y i t)`.
  have hev_gt : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, T₀ < t :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht₀)
  have hev_Qne : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, Q (y i t) ≠ 0 :=
    hQ_tendsto.eventually_ne hgY₀_ne
  have hev_ne : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, t ≠ t₀ :=
    eventually_nhdsWithin_of_forall fun _ ht => ht
  refine hquot_tendsto.congr' ?_
  filter_upwards [hev_gt, hev_Qne, hev_ne] with t ht htQ htne
  have htsub : t - t₀ ≠ 0 := sub_ne_zero.mpr htne
  have hg_t : evalReal g t (y i t) = 0 := hy_root i t ht
  have hg_t₀ : evalReal g t₀ y₀ = 0 := hy_root i t₀ ht₀
  have hsum_zero : (t - t₀) * A t + (y i t - y₀) * Q (y i t) = 0 := by
    have h1 : (t - t₀) * A t = evalReal g t (y i t) - evalReal g t₀ (y i t) := by
      dsimp only [A]
      rw [Finset.mul_sum]
      have hdeg1 : (specReal g t).natDegree < d := Nat.lt_succ_of_le Polynomial.natDegree_map_le
      have hdeg2 : (specReal g t₀).natDegree < d := Nat.lt_succ_of_le Polynomial.natDegree_map_le
      unfold evalReal
      rw [Polynomial.eval_eq_sum_range' hdeg1, Polynomial.eval_eq_sum_range' hdeg2,
        ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      simp only [specReal, Polynomial.coeff_map, evalIntToReal_apply, slope_def_field]
      field_simp [htsub]
    rw [h1, ← hQ_fac (y i t), hg_t, hg_t₀]
    ring
  rw [slope_def_field]
  change -A t / Q (y i t) = (y i t - y₀) / (t - t₀)
  field_simp [htsub, htQ]
  linarith

/-! ### 4.4 Eventual monotonicity and iterated MVT decay -/

/-- If `f` has derivative `f'` on `(T, ∞)` and `f'` is continuous and either identically zero or
nowhere zero on `(T, ∞)`, then `f` is either monotone or antitone on `(T, ∞)`. -/
private theorem monotoneOn_or_antitoneOn_of_deriv_dichotomy {T : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ t > T, HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Set.Ioi T))
    (hdich : (∀ t > T, f' t = 0) ∨ (∀ t > T, f' t ≠ 0)) :
    MonotoneOn f (Set.Ioi T) ∨ AntitoneOn f (Set.Ioi T) := by
  have hf_cont : ContinuousOn f (Set.Ioi T) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hf_wd : ∀ t ∈ interior (Set.Ioi T), HasDerivWithinAt f (f' t) (interior (Set.Ioi T)) t :=
    fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt
  rcases hdich with hzero | hnz
  · left
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi T) hf_cont hf_wd
      fun t ht => le_of_eq (hzero t (interior_subset ht)).symm
  · have ht0 : T < T + 1 := by linarith
    rcases lt_or_gt_of_ne (hnz (T + 1) ht0) with hneg | hpos
    · right
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi T) hf_cont hf_wd fun t ht => ?_
      have ht' : T < t := interior_subset ht
      by_contra hgt
      push Not at hgt
      rcases le_or_gt t (T + 1) with hle | hlt
      · have hsub : Set.Icc t (T + 1) ⊆ Set.Ioi T := fun x hx => lt_of_lt_of_le ht' hx.1
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle (hcont.mono hsub)
          (⟨le_of_lt hneg, le_of_lt hgt⟩ : (0 : ℝ) ∈ Set.Icc _ _)
        exact hnz c (hsub hc) hc0
      · have hsub : Set.Icc (T + 1) t ⊆ Set.Ioi T := fun x hx => lt_of_lt_of_le ht0 hx.1
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (le_of_lt hlt) (hcont.mono hsub)
          (⟨le_of_lt hneg, le_of_lt hgt⟩ : (0 : ℝ) ∈ Set.Icc _ _)
        exact hnz c (hsub hc) hc0
    · left
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi T) hf_cont hf_wd fun t ht => ?_
      have ht' : T < t := interior_subset ht
      by_contra hlt0
      push Not at hlt0
      rcases le_or_gt t (T + 1) with hle | hlt
      · have hsub : Set.Icc t (T + 1) ⊆ Set.Ioi T := fun x hx => lt_of_lt_of_le ht' hx.1
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle (hcont.mono hsub)
          (⟨le_of_lt hlt0, le_of_lt hpos⟩ : (0 : ℝ) ∈ Set.Icc _ _)
        exact hnz c (hsub hc) hc0
      · have hsub : Set.Icc (T + 1) t ⊆ Set.Ioi T := fun x hx => lt_of_lt_of_le ht0 hx.1
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (le_of_lt hlt) (hcont.mono hsub)
          (⟨le_of_lt hlt0, le_of_lt hpos⟩ : (0 : ℝ) ∈ Set.Icc _ _)
        exact hnz c (hsub hc) hc0

/-- **3-line MVT decay step:** If `|f(t)| ≤ C * t ^ m` on `(T, ∞)` (`T ≥ 1`, `m : ℤ`) and `f'` is
monotone or antitone on `(T, ∞)`, then `|f'(t)| ≤ C' * t ^ (m - 1)` on `(2 * T, ∞)`. -/
private theorem abs_deriv_le_zpow_of_monotone {T C : ℝ} {m : ℤ} {f f' : ℝ → ℝ}
    (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hderiv : ∀ t > T, HasDerivAt f (f' t) t)
    (hbound : ∀ t > T, |f t| ≤ C * t ^ m)
    (hmono : MonotoneOn f' (Set.Ioi T) ∨ AntitoneOn f' (Set.Ioi T)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t > 2 * T, |f' t| ≤ C' * t ^ (m - 1) := by
  let C' : ℝ := 2 * C * (1 + (2 : ℝ) ^ m.natAbs)
  have hC' : 0 ≤ C' := by positivity
  refine ⟨C', hC', fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hhalf_gt : T < t / 2 := by linarith
  have hhalf_lt : t / 2 < t := half_lt_self ht_pos
  have ht_lt_2t : t < 2 * t := lt_two_mul_self ht_pos
  have h1 : ∃ ξ₁ ∈ Set.Ioo (t / 2) t, f' ξ₁ = (f t - f (t / 2)) / (t - t / 2) :=
    exists_hasDerivAt_eq_slope f f' hhalf_lt
      (fun x hx => (hderiv x (lt_of_lt_of_le hhalf_gt hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (lt_trans hhalf_gt hx.1))
  have h2 : ∃ ξ₂ ∈ Set.Ioo t (2 * t), f' ξ₂ = (f (2 * t) - f t) / (2 * t - t) :=
    exists_hasDerivAt_eq_slope f f' ht_lt_2t
      (fun x hx => (hderiv x (lt_of_lt_of_le (by linarith) hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (lt_trans (by linarith) hx.1))
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := h1
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := h2
  have h2pow_ge : ∀ z : ℤ, z.natAbs = m.natAbs → (2 : ℝ) ^ z ≤ (2 : ℝ) ^ m.natAbs := by
    intro z hz
    rw [← hz]
    cases z with
    | ofNat n => simp
    | negSucc n =>
      have hle : (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ 1 := by
        rw [zpow_neg, inv_le_one₀ (by positivity)]
        exact one_le_zpow₀ (by norm_num) (by omega)
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      exact le_trans hle hge
  have hhalf_zpow : (t / 2) ^ m ≤ (2 : ℝ) ^ m.natAbs * t ^ m := by
    rw [div_zpow, div_eq_mul_inv, mul_comm, ← zpow_neg]
    exact mul_le_mul_of_nonneg_right (h2pow_ge (-m) (Int.natAbs_neg m))
      (zpow_nonneg (le_of_lt ht_pos) m)
  have htwo_zpow : (2 * t) ^ m ≤ (2 : ℝ) ^ m.natAbs * t ^ m := by
    rw [mul_zpow]
    exact mul_le_mul_of_nonneg_right (h2pow_ge m rfl) (zpow_nonneg (le_of_lt ht_pos) m)
  have hb₁ : |f' ξ₁| ≤ C' * t ^ (m - 1) := by
    rw [hξ₁_eq, abs_div, abs_of_pos (by linarith : 0 < t - t / 2)]
    have hnum : |f t - f (t / 2)| ≤ C * (1 + (2 : ℝ) ^ m.natAbs) * t ^ m := by
      calc |f t - f (t / 2)| ≤ |f t| + |f (t / 2)| := abs_sub _ _
        _ ≤ C * t ^ m + C * (t / 2) ^ m := add_le_add (hbound t (by linarith)) (hbound (t / 2) hhalf_gt)
        _ ≤ C * t ^ m + C * ((2 : ℝ) ^ m.natAbs * t ^ m) :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hhalf_zpow hC)
        _ = C * (1 + (2 : ℝ) ^ m.natAbs) * t ^ m := by ring
    have hden : t - t / 2 = t / 2 := by ring
    rw [hden, div_div_eq_mul_div, mul_comm _ 2]
    have hzsub : t ^ m / t = t ^ (m - 1) := by
      rw [zpow_sub_one₀ (ne_of_gt ht_pos), div_eq_mul_inv]
    calc 2 * |f t - f (t / 2)| / t
        ≤ 2 * (C * (1 + (2 : ℝ) ^ m.natAbs) * t ^ m) / t := by
          apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (le_of_lt ht_pos)
      _ = C' * (t ^ m / t) := by dsimp only [C']; ring
      _ = C' * t ^ (m - 1) := by rw [hzsub]
  have hb₂ : |f' ξ₂| ≤ C' * t ^ (m - 1) := by
    rw [hξ₂_eq, abs_div, abs_of_pos (by linarith : 0 < 2 * t - t)]
    have hnum : |f (2 * t) - f t| ≤ C * (1 + (2 : ℝ) ^ m.natAbs) * t ^ m := by
      calc |f (2 * t) - f t| ≤ |f (2 * t)| + |f t| := abs_sub _ _
        _ ≤ C * (2 * t) ^ m + C * t ^ m := add_le_add (hbound (2 * t) (by linarith)) (hbound t (by linarith))
        _ ≤ C * ((2 : ℝ) ^ m.natAbs * t ^ m) + C * t ^ m :=
            add_le_add (mul_le_mul_of_nonneg_left htwo_zpow hC) (le_refl _)
        _ = C * (1 + (2 : ℝ) ^ m.natAbs) * t ^ m := by ring
    have hden : 2 * t - t = t := by ring
    rw [hden]
    have hzsub : t ^ m / t = t ^ (m - 1) := by
      rw [zpow_sub_one₀ (ne_of_gt ht_pos), div_eq_mul_inv]
    calc |f (2 * t) - f t| / t
        ≤ C * (1 + (2 : ℝ) ^ m.natAbs) * t ^ m / t :=
          div_le_div_of_nonneg_right hnum (le_of_lt ht_pos)
      _ = C * (1 + (2 : ℝ) ^ m.natAbs) * (t ^ m / t) := by ring
      _ = C * (1 + (2 : ℝ) ^ m.natAbs) * t ^ (m - 1) := by rw [hzsub]
      _ ≤ C' * t ^ (m - 1) := by
          apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (le_of_lt ht_pos) _)
          dsimp only [C']
          have : 0 ≤ C * (1 + (2 : ℝ) ^ m.natAbs) := by positivity
          linarith
  have hξ₁_mem : ξ₁ ∈ Set.Ioi T := lt_trans hhalf_gt hξ₁.1
  have ht_mem : t ∈ Set.Ioi T := by show T < t; linarith
  have hξ₂_mem : ξ₂ ∈ Set.Ioi T := lt_trans ht_mem hξ₂.1
  rcases hmono with hm | ha
  · have hle₁ : f' ξ₁ ≤ f' t := hm hξ₁_mem ht_mem (le_of_lt hξ₁.2)
    have hle₂ : f' t ≤ f' ξ₂ := hm ht_mem hξ₂_mem (le_of_lt hξ₂.1)
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp hb₁).1], by linarith [(abs_le.mp hb₂).2]⟩
  · have hle₁ : f' t ≤ f' ξ₁ := ha hξ₁_mem ht_mem (le_of_lt hξ₁.2)
    have hle₂ : f' ξ₂ ≤ f' t := ha ht_mem hξ₂_mem (le_of_lt hξ₂.1)
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp hb₂).1], by linarith [(abs_le.mp hb₁).2]⟩

/-! ### 4.5 Divided-difference Rolle theorem and polynomial-branch elimination -/

/-- Helper: formal `k`-th derivative of a real polynomial of degree `≤ k` is the constant
`k! * p.coeff k`. -/
private theorem iterate_derivative_eval_of_natDegree_le {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (x : ℝ) : (Polynomial.derivative^[k] p).eval x = (k.factorial : ℝ) * p.coeff k := by
  have hp_sum : p = ∑ i ∈ Finset.range (k + 1), Polynomial.C (p.coeff i) * X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range' p (k + 1) (Nat.lt_succ_of_le hp)]
    apply Finset.sum_congr rfl
    intro i _
    exact (Polynomial.C_mul_X_pow_eq_monomial (a := p.coeff i) (n := i)).symm
  conv_lhs => rw [hp_sum]
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
      Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, mul_comm]
  · intro i hi hik
    have hilt : i < k := by have := Finset.mem_range.mp hi; omega
    have hdeg : (Polynomial.C (p.coeff i) * X ^ i).natDegree < k :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [Polynomial.natDegree_X_pow]; exact hilt)
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

/-- **Divided-difference Mean Value Theorem (iterated Rolle):**
If `f 0, f 1, …, f k` satisfy `HasDerivAt (f j) (f (j + 1) x) x` on `(T, ∞)` (`1 ≤ k`) and
`t : Fin (k + 1) → ℝ` is strictly increasing with `T < t 0`, then there exists
`ξ ∈ (t 0, t (Fin.last k))` such that
`f k ξ = k! * ∑ i, f 0 (t i) / ∏ j ≠ i, (t i - t j)`. -/
private theorem exists_iterated_deriv_eq_dividedDiff {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (f : ℕ → ℝ → ℝ) (hderiv : ∀ j < k, ∀ x > T, HasDerivAt (f j) (f (j + 1) x) x)
    (t : Fin (k + 1) → ℝ) (ht_mono : StrictMono t) (ht0 : T < t 0) :
    ∃ ξ ∈ Set.Ioo (t 0) (t (Fin.last k)),
      f k ξ = (k.factorial : ℝ) *
        ∑ i : Fin (k + 1), f 0 (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
  classical
  -- Construct the Lagrange interpolating polynomial `p ∈ ℝ[X]` of degree `≤ k`.
  let denom : Fin (k + 1) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (t i - t j)
  have hdenom_ne : ∀ i : Fin (k + 1), denom i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (ht_mono.injective.ne (Finset.mem_erase.mp hj).1.symm)
  let p : ℝ[X] :=
    ∑ i : Fin (k + 1), Polynomial.C (f 0 (t i) / denom i) *
      ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (t j))
  have hp_eval : ∀ m : Fin (k + 1), p.eval (t m) = f 0 (t m) := by
    intro m
    dsimp only [p]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod : (∏ j ∈ Finset.univ.erase m, (X - Polynomial.C (t j)).eval (t m)) = denom m := by
        apply Finset.prod_congr rfl
        intro j _
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hprod, div_mul_cancel₀ _ (hdenom_ne m)]
    · intro i _ him
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hmem : m ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩
      have hzero : (∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (t j)).eval (t m)) = 0 :=
        Finset.prod_eq_zero hmem (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ m) h
  have hprod_monic : ∀ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (t j))).Monic :=
    fun i => Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (t j)
  have hprod_deg : ∀ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (t j))).natDegree = k := by
    intro i
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (t j)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hp_deg : p.natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun i _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq (hprod_deg i))
  have hp_coeff : p.coeff k = ∑ i : Fin (k + 1), f 0 (t i) / denom i := by
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    have hlead : (∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (t j))).coeff k = 1 := by
      have h1 := (hprod_monic i).coeff_natDegree
      rw [hprod_deg i] at h1
      exact h1
    rw [Polynomial.coeff_C_mul, hlead, mul_one]
  -- Define `h j x = f j x - (derivative^[j] p).eval x`.
  let h : ℕ → ℝ → ℝ := fun j x => f j x - (Polynomial.derivative^[j] p).eval x
  have hh_deriv : ∀ j < k, ∀ x > T, HasDerivAt (h j) (h (j + 1) x) x := by
    intro j hj x hx
    dsimp only [h]
    have hp_d : HasDerivAt (fun s => (Polynomial.derivative^[j] p).eval s)
        ((Polynomial.derivative^[j + 1] p).eval x) x := by
      rw [Function.iterate_succ_apply']
      exact (Polynomial.derivative^[j] p).hasDerivAt x
    exact (hderiv j hj x hx).sub hp_d
  -- By induction on `j ≤ k`, `h j` has `k + 1 - j` strictly increasing zeros in `[t 0, t (Fin.last k)]`
  -- (and strictly inside `(t 0, t (Fin.last k))` once `j ≥ 1`).
  have hrolle : ∀ j ≤ k, ∃ s : Fin (k + 1 - j) → ℝ,
      StrictMono s ∧
      (∀ i, t 0 ≤ s i ∧ s i ≤ t (Fin.last k)) ∧
      (1 ≤ j → ∀ i, t 0 < s i ∧ s i < t (Fin.last k)) ∧
      (∀ i, h j (s i) = 0) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨t, ht_mono, fun i => ⟨ht_mono.monotone (Fin.zero_le i), ht_mono.monotone (Fin.le_last i)⟩,
        fun h1 => by omega, fun i => ?_⟩
      simp only [h, Function.iterate_zero, id_eq, hp_eval i, sub_self]
    | succ j ih =>
      obtain ⟨s, hs_mono, hs_Icc, _, hs_zero⟩ := ih (by omega)
      have hstep : ∀ i : Fin (k + 1 - (j + 1)),
          ∃ z ∈ Set.Ioo (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩), h (j + 1) z = 0 := by
        intro i
        have hlt : s ⟨i.1, by omega⟩ < s ⟨i.1 + 1, by omega⟩ :=
          hs_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        have hT_lt : T < s ⟨i.1, by omega⟩ := lt_of_lt_of_le ht0 (hs_Icc _).1
        exact exists_hasDerivAt_eq_zero hlt
          (fun x hx => (hh_deriv j (by omega) x (lt_of_lt_of_le hT_lt hx.1)).continuousAt.continuousWithinAt)
          ((hs_zero _).trans (hs_zero _).symm)
          (fun x hx => hh_deriv j (by omega) x (lt_trans hT_lt hx.1))
      choose s' hs'_Ioo hs'_zero using hstep
      have hs'_strict : StrictMono s' := by
        intro a b hab
        have hle : s ⟨a.1 + 1, by omega⟩ ≤ s ⟨b.1, by omega⟩ :=
          hs_mono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hab))
        exact lt_trans (lt_of_lt_of_le (hs'_Ioo a).2 hle) (hs'_Ioo b).1
      have hs'_open : ∀ i, t 0 < s' i ∧ s' i < t (Fin.last k) := fun i =>
        ⟨lt_of_le_of_lt (hs_Icc _).1 (hs'_Ioo i).1, lt_of_lt_of_le (hs'_Ioo i).2 (hs_Icc _).2⟩
      exact ⟨s', hs'_strict, fun i => ⟨le_of_lt (hs'_open i).1, le_of_lt (hs'_open i).2⟩,
        fun _ => hs'_open, hs'_zero⟩
  obtain ⟨s, -, -, hs_open, hs_zero⟩ := hrolle k (le_refl k)
  let i0 : Fin (k + 1 - k) := ⟨0, by omega⟩
  refine ⟨s i0, hs_open hk i0, ?_⟩
  have h0 := hs_zero i0
  dsimp only [h] at h0
  rw [iterate_derivative_eval_of_natDegree_le hp_deg, hp_coeff] at h0
  linarith

/-- If `f 0, …, f k` satisfy `HasDerivAt (f j) (f (j + 1) x) x` on `(T, ∞)` and `f k ≡ 0` on
`(T, ∞)`, then `f 0` agrees with a real polynomial of degree `< k` on `(T, ∞)`. -/
private theorem exists_poly_eq_of_iterated_deriv_eq_zero {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (f : ℕ → ℝ → ℝ) (hderiv : ∀ j < k, ∀ x > T, HasDerivAt (f j) (f (j + 1) x) x)
    (hzero : ∀ x > T, f k x = 0) :
    ∃ q : ℝ[X], q.natDegree < k ∧ ∀ x > T, f 0 x = q.eval x := by
  induction k generalizing f with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨Polynomial.C (f 0 (T + 1)), by simp, fun x hx => ?_⟩
      rw [Polynomial.eval_C]
      rcases lt_trichotomy x (T + 1) with hlt | rfl | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f 0) (f 1) hlt
          (fun s hs => (hderiv 0 (by omega) s (lt_of_lt_of_le hx hs.1)).continuousAt.continuousWithinAt)
          (fun s hs => hderiv 0 (by omega) s (lt_trans hx hs.1))
        rw [hzero c (lt_trans hx hc.1)] at hslope
        have hne : T + 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        have : f 0 (T + 1) - f 0 x = 0 := by
          have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
          exact this
        linarith
      · rfl
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f 0) (f 1) hgt
          (fun s hs => (hderiv 0 (by omega) s (lt_of_lt_of_le (by linarith) hs.1)).continuousAt.continuousWithinAt)
          (fun s hs => hderiv 0 (by omega) s (lt_trans (by linarith) hs.1))
        rw [hzero c (lt_trans (by linarith) hc.1)] at hslope
        have hne : x - (T + 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        have : f 0 x - f 0 (T + 1) = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
        linarith
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨q', hq'_deg, hq'_eq⟩ := ih hm1 (fun j => f (j + 1))
        (fun j hj x hx => hderiv (j + 1) (by omega) x hx) hzero
      -- Formal antiderivative `Q(X) = ∑ i ∈ range m, C (q'.coeff i / (i + 1)) * X ^ (i + 1)`.
      let Q : ℝ[X] := ∑ i ∈ Finset.range m,
        Polynomial.C (q'.coeff i / ((i + 1 : ℕ) : ℝ)) * X ^ (i + 1)
      have hQ_deriv : Polynomial.derivative Q = q' := by
        dsimp only [Q]
        rw [map_sum]
        have hterm : ∀ i ∈ Finset.range m,
            Polynomial.derivative (Polynomial.C (q'.coeff i / ((i + 1 : ℕ) : ℝ)) * X ^ (i + 1)) =
            Polynomial.monomial i (q'.coeff i) := by
          intro i _
          rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow]
          have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
          rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_monomial, Nat.add_sub_cancel,
            div_mul_cancel₀ _ hne]
        rw [Finset.sum_congr rfl hterm]
        exact (Polynomial.as_sum_range' q' m hq'_deg).symm
      have hQ_deg : Q.natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le m, fun i hi => ?_⟩
        have him : i < m := Finset.mem_range.mp hi
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
      -- Then `(f 0 - Q)` has zero derivative on `(T, ∞)`, hence is constant `c`.
      let c : ℝ := f 0 (T + 1) - Q.eval (T + 1)
      refine ⟨Q + Polynomial.C c, ?_, fun x hx => ?_⟩
      · have hC0 : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
        have hle : (Q + Polynomial.C c).natDegree ≤ max Q.natDegree 0 := by
          rw [← hC0]; exact Polynomial.natDegree_add_le Q (Polynomial.C c)
        omega
      · rw [Polynomial.eval_add, Polynomial.eval_C]
        have hd0 : ∀ s > T, HasDerivAt (fun u => f 0 u - Q.eval u) 0 s := by
          intro s hs
          have h1 := (hderiv 0 (by omega) s hs).sub (Q.hasDerivAt s)
          rw [hQ_deriv, hq'_eq s hs, sub_self] at h1
          exact h1
        have hconst : f 0 x - Q.eval x = c := by
          dsimp only [c]
          rcases lt_trichotomy x (T + 1) with hlt | rfl | hgt
          · obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => f 0 u - Q.eval u) (fun _ => 0) hlt
              (fun s hs => (hd0 s (lt_of_lt_of_le hx hs.1)).continuousAt.continuousWithinAt)
              (fun s hs => hd0 s (lt_trans hx hs.1))
            have hne : T + 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
            have hsub0 : (f 0 (T + 1) - Q.eval (T + 1)) - (f 0 x - Q.eval x) = 0 :=
              (div_eq_zero_iff.mp hslope.symm).resolve_right hne
            linarith
          · rfl
          · obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => f 0 u - Q.eval u) (fun _ => 0) hgt
              (fun s hs => (hd0 s (lt_of_lt_of_le (by linarith) hs.1)).continuousAt.continuousWithinAt)
              (fun s hs => hd0 s (lt_trans (by linarith) hs.1))
            have hne : x - (T + 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
            have hsub0 : (f 0 x - Q.eval x) - (f 0 (T + 1) - Q.eval (T + 1)) = 0 :=
              (div_eq_zero_iff.mp hslope.symm).resolve_right hne
            linarith
        linarith

/-- Helper: if a real polynomial `q` of degree `< k` agrees with a branch `g(t, q(t)) = 0` on
`(T, ∞)` for monic irreducible `g ∈ ℤ[T][Y]` of `Y`-degree `≥ 2`, then at most `k - 1`
integers `t > T` satisfy `∃ z : ℤ, q.eval t = z`. -/
private theorem card_int_values_poly_branch_le (g : ℤ[X][X]) (hg_deg : 2 ≤ g.natDegree)
    (hg_irr : Irreducible (toRatFuncPoly g)) {k : ℕ} {T : ℝ} {q : ℝ[X]} (hq_deg : q.natDegree < k)
    (hq_root : ∀ x > T, evalReal g x (q.eval x) = 0)
    (S : Finset ℕ) (hS : ∀ n ∈ S, T < (n : ℝ) ∧ ∃ z : ℤ, q.eval (n : ℝ) = (z : ℝ)) :
    S.card < k := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hge
  have hz_ex : ∀ n : S', ∃ z : ℤ, q.eval ((n : ℕ) : ℝ) = (z : ℝ) := fun n => (hS n.1 (hS'_sub n.2)).2
  choose z hz using hz_ex
  let nodes : S' → ℚ := fun n => ((n : ℕ) : ℚ)
  have hnodes_inj : Set.InjOn nodes (Finset.univ : Finset S') := by
    intro a _ b _ heq
    exact Subtype.ext (Nat.cast_injective heq)
  let pQ : ℚ[X] := Lagrange.interpolate Finset.univ nodes (fun n => (z n : ℚ))
  have hpQ_deg_lt : pQ.degree < (k : ℕ) := by
    have hlt := Lagrange.degree_interpolate_lt (fun n : S' => (z n : ℚ)) hnodes_inj
    rwa [Finset.card_univ, Fintype.card_coe, hS'_card] at hlt
  have hpQ_natDeg : pQ.natDegree < k := by
    by_cases h0 : pQ = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := (Polynomial.degree_lt_iff_coeff_zero pQ k).mp hpQ_deg_lt
      exact Nat.lt_of_not_ge fun hge' => Polynomial.leadingCoeff_ne_zero.mpr h0 (this pQ.natDegree hge')
  -- `q` and `pQ.map (Rat.castHom ℝ)` both have degree `< k` and agree at `k` distinct points `S'`,
  -- hence `q = pQ.map (Rat.castHom ℝ)`!
  have hq_eq : q = pQ.map (Rat.castHom ℝ) := by
    apply sub_eq_zero.mp
    by_contra hne
    have hdeg_lt : (q - pQ.map (Rat.castHom ℝ)).natDegree < k :=
      (Polynomial.natDegree_sub_le _ _).trans_lt
        (max_lt hq_deg ((Polynomial.natDegree_map_le).trans_lt hpQ_natDeg))
    have hsub_roots : S'.image (fun n : ℕ => (n : ℝ)) ⊆ (q - pQ.map (Rat.castHom ℝ)).roots.toFinset := by
      intro x hx
      obtain ⟨n, hnS', rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_map]
      have h1 : q.eval (n : ℝ) = (z ⟨n, hnS'⟩ : ℝ) := hz ⟨n, hnS'⟩
      have h2 : pQ.eval₂ (Rat.castHom ℝ) (n : ℝ) = (z ⟨n, hnS'⟩ : ℝ) := by
        have hnode : (n : ℝ) = (Rat.castHom ℝ) (nodes ⟨n, hnS'⟩) := by simp [nodes]
        conv_lhs => rw [hnode]
        rw [Polynomial.eval₂_hom, Lagrange.eval_interpolate_at_node _ hnodes_inj (Finset.mem_univ ⟨n, hnS'⟩)]
        simp
      rw [h1, h2, sub_self]
    have hcard_le : (S'.image (fun n : ℕ => (n : ℝ))).card ≤ (q - pQ.map (Rat.castHom ℝ)).natDegree :=
      (Finset.card_le_card hsub_roots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    rw [Finset.card_image_of_injective S' Nat.cast_injective, hS'_card] at hcard_le
    omega
  -- Therefore `evalReal g x (pQ.eval x) = 0` for all `x > T`, so `g(T, pQ(T)) = 0` in `ℚ[T]`!
  let gQ : ℚ[X][X] := g.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
  let compPoly : ℚ[X] := gQ.eval pQ
  have hcomp_zero_real : ∀ x > T, (compPoly.map (Rat.castHom ℝ)).eval x = 0 := by
    intro x hx
    have h1 : (compPoly.map (Rat.castHom ℝ)).eval x = evalReal g x (q.eval x) := by
      rw [hq_eq]
      dsimp only [compPoly, gQ]
      have h_eval_hom : ∀ (F : ℤ[X][X]),
          (((F.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).eval pQ).map (Rat.castHom ℝ)).eval x =
          evalReal F x ((pQ.map (Rat.castHom ℝ)).eval x) := by
        intro F
        induction F using Polynomial.induction_on' with
        | add A B hA hB =>
          simp only [Polynomial.map_add, Polynomial.eval_add, evalReal_add, hA, hB]
        | monomial m a =>
          simp only [Polynomial.map_monomial, Polynomial.eval_monomial, evalReal_monomial,
            Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow]
          congr 1
          change ((a.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).eval x = evalRealPoly a x
          rw [Polynomial.map_map]
          unfold evalRealPoly
          congr 2
      exact h_eval_hom g
    rw [h1]
    exact hq_root x hx
  have hcomp_zero : compPoly = 0 := by
    by_contra hne
    have hRne : compPoly.map (Rat.castHom ℝ) ≠ 0 := fun h0 =>
      hne (Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective (by rw [h0, Polynomial.map_zero]))
    let M0 : ℕ := Nat.ceil (max 0 T) + 1
    let Nset : Finset ℕ := Finset.Ico M0 (M0 + (compPoly.map (Rat.castHom ℝ)).natDegree + 1)
    have hsub : Nset.image (fun n : ℕ => (n : ℝ)) ⊆ (compPoly.map (Rat.castHom ℝ)).roots.toFinset := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      have hnM : M0 ≤ n := (Finset.mem_Ico.mp hn).1
      have hT_lt : T < (n : ℝ) := by
        have hceil : max 0 T ≤ (Nat.ceil (max 0 T) : ℝ) := Nat.le_ceil _
        have h1 : (M0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
        have h2 : T ≤ max 0 T := le_max_right 0 T
        dsimp only [M0] at h1
        push_cast at h1
        linarith
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr (hcomp_zero_real (n : ℝ) hT_lt))
    have hcard_le := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    rw [Finset.card_image_of_injective Nset Nat.cast_injective, Nat.card_Ico] at hcard_le
    omega
  -- Thus `algebraMap ℚ[X] (RatFunc ℚ) pQ` is a root of `toRatFuncPoly g` in `RatFunc ℚ`!
  let u : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) pQ
  have hroot_gF : (toRatFuncPoly g).IsRoot u := by
    have hmap_comp : (toRatFuncPoly g).eval u = algebraMap ℚ[X] (RatFunc ℚ) compPoly := by
      dsimp only [toRatFuncPoly, compPoly, gQ, u]
      have h1 : intPolyToRatFunc = (algebraMap ℚ[X] (RatFunc ℚ)).comp
          (Polynomial.mapRingHom (Int.castRingHom ℚ)) := rfl
      rw [h1, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [Polynomial.IsRoot, hmap_comp, hcomp_zero, map_zero]
  -- Contradiction: an irreducible polynomial of degree `≥ 2` over a field has no root!
  have hdvd : (X - Polynomial.C u) ∣ toRatFuncPoly g := Polynomial.dvd_iff_isRoot.mpr hroot_gF
  obtain ⟨W, hW⟩ := hdvd
  rcases hg_irr.isUnit_or_isUnit hW with hu | hWu
  · exact Polynomial.not_isUnit_X_sub_C u hu
  · have hW0 : W.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hWu
    have hdeg_g : (toRatFuncPoly g).natDegree = 1 := by
      have hWne : W ≠ 0 := hWu.ne_zero
      rw [hW, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C u).ne_zero hWne,
        Polynomial.natDegree_X_sub_C, hW0]
    have hdeg_le : (toRatFuncPoly g).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective intPolyToRatFunc_injective g
    omega

/-- Helper: counting bound for a single non-polynomial branch `y` with `|y^(k)(t)| ≤ C_k / t`
and `y^(k)(t) ≠ 0` on `(T₂, ∞)`. For every `L ≥ 1`, above `X₀(L)` every block `[a, a + L)`
contains at most `k` integers `n` with `∃ z : ℤ, y n = z`. -/
private theorem card_block_le_of_iterated_deriv_decay {k : ℕ} (hk : 1 ≤ k) {T₂ Ck : ℝ}
    (hT₂ : 1 ≤ T₂) (hCk : 0 ≤ Ck)
    (f : ℕ → ℝ → ℝ)
    (hderiv : ∀ j < k, ∀ x > T₂, HasDerivAt (f j) (f (j + 1) x) x)
    (hnz : ∀ x > T₂, f k x ≠ 0)
    (hdecay : ∀ x > T₂, |f k x| ≤ Ck / x)
    {L a : ℕ} (hL : 1 ≤ L) (ha_T : T₂ < (a : ℝ)) (ha_bound : Ck * (L : ℝ) ^ ((k + 1) * k) < (a : ℝ))
    (S : Finset ℕ) (hS_sub : ∀ n ∈ S, a ≤ n ∧ n < a + L)
    (hS_int : ∀ n ∈ S, ∃ z : ℤ, f 0 (n : ℝ) = (z : ℝ)) :
    S.card ≤ k := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  let tNat : Fin (k + 1) ↪o ℕ := S'.orderEmbOfFin hS'_card
  let tZ : Fin (k + 1) → ℤ := fun i => (tNat i : ℤ)
  let tR : Fin (k + 1) → ℝ := fun i => (tNat i : ℝ)
  have htR_mono : StrictMono tR := fun i j hij => Nat.cast_lt.mpr (tNat.strictMono hij)
  have ht0_ge : a ≤ tNat 0 := (hS_sub (tNat 0) (hS'_sub (Finset.orderEmbOfFin_mem S' hS'_card 0))).1
  have ht0_gt : T₂ < tR 0 := lt_of_lt_of_le ha_T (Nat.cast_le.mpr ht0_ge)
  obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_iterated_deriv_eq_dividedDiff hk f hderiv tR htR_mono ht0_gt
  have hξ_gt_a : (a : ℝ) < ξ := lt_of_le_of_lt (Nat.cast_le.mpr ht0_ge) hξ_Ioo.1
  have hξ_gt_T₂ : T₂ < ξ := lt_trans ha_T hξ_gt_a
  have hfk_ne : f k ξ ≠ 0 := hnz ξ hξ_gt_T₂
  -- Clear denominators of the divided difference by multiplying by the full Vandermonde product.
  let denomZ : Fin (k + 1) → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, (tZ i - tZ j)
  let PdenZ : ℤ := ∏ i : Fin (k + 1), denomZ i
  have hdenomZ_ne : ∀ i, denomZ i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (Int.ofNat_injective.ne (tNat.injective.ne (Finset.mem_erase.mp hj).1.symm))
  have hPdenZ_ne : PdenZ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdenomZ_ne i
  have hz_ex : ∀ i : Fin (k + 1), ∃ z : ℤ, f 0 (tR i) = (z : ℝ) :=
    fun i => hS_int (tNat i) (hS'_sub (Finset.orderEmbOfFin_mem S' hS'_card i))
  choose z hz using hz_ex
  let numZ : ℤ := ∑ i : Fin (k + 1), z i * (∏ i' ∈ Finset.univ.erase i, denomZ i')
  have hdiv_eq : (PdenZ : ℝ) *
      (∑ i : Fin (k + 1), f 0 (tR i) / ∏ j ∈ Finset.univ.erase i, (tR i - tR j)) = (numZ : ℝ) := by
    rw [Finset.mul_sum]
    dsimp only [numZ]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have hPsplit : PdenZ = denomZ i * ∏ i' ∈ Finset.univ.erase i, denomZ i' :=
      (Finset.mul_prod_erase Finset.univ denomZ (Finset.mem_univ i)).symm
    have hdenom_cast : (denomZ i : ℝ) = ∏ j ∈ Finset.univ.erase i, (tR i - tR j) := by
      dsimp only [denomZ, tZ, tR]
      push_cast
      rfl
    have hdenomR_ne : (denomZ i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hdenomZ_ne i)
    rw [hz i, hPsplit, ← hdenom_cast]
    push_cast
    field_simp [hdenomR_ne]
  have hnumZ_ne : numZ ≠ 0 := by
    intro h0
    have hsum0 : (∑ i : Fin (k + 1), f 0 (tR i) / ∏ j ∈ Finset.univ.erase i, (tR i - tR j)) = 0 := by
      have := hdiv_eq
      rw [h0, Int.cast_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (Int.cast_ne_zero.mpr hPdenZ_ne)
    rw [hsum0, mul_zero] at hξ_eq
    exact hfk_ne hξ_eq
  have hnum_ge_one : (1 : ℝ) ≤ |(numZ : ℝ)| := by
    have : (1 : ℤ) ≤ |numZ| := Int.one_le_abs hnumZ_ne
    exact_mod_cast this
  -- Upper bound on `|PdenZ|`: each factor `|tZ i - tZ j| ≤ L`, and there are `(k + 1) * k` factors.
  have hPden_le : |(PdenZ : ℝ)| ≤ (L : ℝ) ^ ((k + 1) * k) := by
    have h1 : ∀ i : Fin (k + 1), |(denomZ i : ℝ)| ≤ (L : ℝ) ^ k := by
      intro i
      dsimp only [denomZ]
      push_cast
      rw [Finset.abs_prod]
      have hcard_er : (Finset.univ.erase i : Finset (Fin (k + 1))).card = k := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      calc ∏ j ∈ Finset.univ.erase i, |(tZ i : ℝ) - (tZ j : ℝ)|
          ≤ ∏ _j ∈ Finset.univ.erase i, (L : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
            have hi_b := hS_sub (tNat i) (hS'_sub (Finset.orderEmbOfFin_mem S' hS'_card i))
            have hj_b := hS_sub (tNat j) (hS'_sub (Finset.orderEmbOfFin_mem S' hS'_card j))
            have hi_R : (a : ℝ) ≤ (tZ i : ℝ) ∧ (tZ i : ℝ) < (a : ℝ) + (L : ℝ) := by
              dsimp only [tZ]; exact ⟨by exact_mod_cast hi_b.1, by exact_mod_cast hi_b.2⟩
            have hj_R : (a : ℝ) ≤ (tZ j : ℝ) ∧ (tZ j : ℝ) < (a : ℝ) + (L : ℝ) := by
              dsimp only [tZ]; exact ⟨by exact_mod_cast hj_b.1, by exact_mod_cast hj_b.2⟩
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
        _ = (L : ℝ) ^ k := by rw [Finset.prod_const, hcard_er]
    dsimp only [PdenZ]
    push_cast
    rw [Finset.abs_prod]
    calc ∏ i : Fin (k + 1), |(denomZ i : ℝ)|
        ≤ ∏ _i : Fin (k + 1), (L : ℝ) ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h1 i
      _ = ((L : ℝ) ^ k) ^ (k + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (L : ℝ) ^ ((k + 1) * k) := by rw [← pow_mul, mul_comm]
  -- Combine: `1 ≤ |numZ| = |PdenZ| * |f k ξ| / k! ≤ L^((k+1)*k) * (Ck / ξ) < L^((k+1)*k) * (Ck / a) < 1`!
  have hfac_ge : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := lt_of_lt_of_le zero_lt_one hfac_ge
  have hdiv_abs : |(numZ : ℝ)| = |(PdenZ : ℝ)| * |f k ξ| / (k.factorial : ℝ) := by
    have hsum_eq : (∑ i : Fin (k + 1), f 0 (tR i) / ∏ j ∈ Finset.univ.erase i, (tR i - tR j)) =
        f k ξ / (k.factorial : ℝ) := by
      rw [hξ_eq, mul_div_cancel_left₀ _ (ne_of_gt hfac_pos)]
    rw [← hdiv_eq, hsum_eq, abs_mul, abs_div, abs_of_pos hfac_pos, mul_div_assoc]
  have hξ_pos : 0 < ξ := lt_trans (by linarith) hξ_gt_T₂
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_trans (by linarith) ha_T
  have hfk_bound : |f k ξ| ≤ Ck / (a : ℝ) :=
    (hdecay ξ hξ_gt_T₂).trans (div_le_div_of_nonneg_left hCk ha_pos (le_of_lt hξ_gt_a))
  have hlt1 : |(numZ : ℝ)| < 1 := by
    rw [hdiv_abs]
    have h1 : |(PdenZ : ℝ)| * |f k ξ| / (k.factorial : ℝ) ≤ |(PdenZ : ℝ)| * |f k ξ| :=
      div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hfac_ge
    have h2 : |(PdenZ : ℝ)| * |f k ξ| ≤ (L : ℝ) ^ ((k + 1) * k) * (Ck / (a : ℝ)) :=
      mul_le_mul hPden_le hfk_bound (abs_nonneg _) (by positivity)
    have h3 : (L : ℝ) ^ ((k + 1) * k) * (Ck / (a : ℝ)) < 1 := by
      rw [mul_div_assoc', div_lt_one ha_pos]
      linarith
    linarith
  linarith

/-- Covering `[X₀, N]` by blocks of length `L`, each containing at most `k` points of a predicate `P`. -/
private theorem card_Icc_filter_le_of_block_bound (P : ℕ → Prop) [DecidablePred P]
    {X₀ L k : ℕ} (hL : 1 ≤ L)
    (hblock : ∀ a : ℕ, X₀ ≤ a → ((Finset.Ico a (a + L)).filter P).card ≤ k) (N : ℕ) :
    ((Finset.Icc 1 N).filter P).card ≤ X₀ + k * (N / L + 1) := by
  classical
  -- Split `Icc 1 N` into points `< X₀` and points in `[X₀, N]`.
  let S := (Finset.Icc 1 N).filter P
  let S_lo := S.filter (fun n => n < X₀)
  let S_hi := S.filter (fun n => X₀ ≤ n)
  have hsplit : S.card ≤ S_lo.card + S_hi.card := by
    have hsub : S ⊆ S_lo ∪ S_hi := fun n hn => by
      by_cases h : n < X₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hlo : S_lo.card ≤ X₀ := by
    have hsub : S_lo ⊆ Finset.range X₀ := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Cover `S_hi` by the `N / L + 1` blocks `[X₀ + q * L, X₀ + (q + 1) * L)` for `q < N / L + 1`.
  have hhi : S_hi.card ≤ k * (N / L + 1) := by
    have hsub : S_hi ⊆ (Finset.range (N / L + 1)).biUnion
        (fun q => (Finset.Ico (X₀ + q * L) (X₀ + q * L + L)).filter P) := by
      intro n hn
      have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
      have hnX : X₀ ≤ n := (Finset.mem_filter.mp hn).2
      have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
      have hnP : P n := (Finset.mem_filter.mp hnS).2
      let q : ℕ := (n - X₀) / L
      have hq_lt : q < N / L + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq_lt, Finset.mem_filter.mpr ⟨?_, hnP⟩⟩
      have hdiv := Nat.div_add_mod (n - X₀) L
      have hmod := Nat.mod_lt (n - X₀) hL
      have hmul : q * L ≤ n - X₀ := by rw [mul_comm]; exact Nat.mul_div_le (n - X₀) L
      have hlt : n - X₀ < q * L + L := by
        have : L * q + (n - X₀) % L = n - X₀ := hdiv
        rw [mul_comm] at this
        omega
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    calc S_hi.card
        ≤ ((Finset.range (N / L + 1)).biUnion
            (fun q => (Finset.Ico (X₀ + q * L) (X₀ + q * L + L)).filter P)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Finset.range (N / L + 1),
            ((Finset.Ico (X₀ + q * L) (X₀ + q * L + L)).filter P).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Finset.range (N / L + 1), k :=
          Finset.sum_le_sum fun q _ => hblock (X₀ + q * L) (Nat.le_add_right _ _)
      _ = k * (N / L + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  change S.card ≤ X₀ + k * (N / L + 1)
  omega

/-! ### 4.6 Counting bound for rational roots and 1-variable Hilbert's Irreducibility Theorem -/

/-- The finite set of integers `t ∈ {1, …, N}` for which `specializeRat g t` has a rational root. -/
noncomputable def ratRootSpecializations (g : ℤ[X][X]) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun t : ℕ => ∃ y : ℚ, (specializeRat g (t : ℤ)).IsRoot y

theorem mem_ratRootSpecializations {g : ℤ[X][X]} {N t : ℕ} :
    t ∈ ratRootSpecializations g N ↔
      t ∈ Finset.Icc 1 N ∧ ∃ y : ℚ, (specializeRat g (t : ℤ)).IsRoot y := by
  classical
  simp only [ratRootSpecializations, Finset.mem_filter]

/-- **Single-polynomial block-density bound (core of Stage 2B):**
For any monic polynomial `g ∈ ℤ[T][Y]` with `2 ≤ g.natDegree` and `Irreducible (toRatFuncPoly g)`,
there exist constants `A, B, D : ℕ` with `1 ≤ D` such that for EVERY `L ≥ 1` and EVERY `N : ℕ`,
`(ratRootSpecializations g N).card ≤ A * L ^ D + B * (N / L) + B`. -/
private theorem exists_block_counting_bound (g : ℤ[X][X]) (hg_monic : g.Monic)
    (hg_deg : 2 ≤ g.natDegree) (hg_irr : Irreducible (toRatFuncPoly g)) :
    ∃ A B D : ℕ, 1 ≤ D ∧ ∀ L N : ℕ, 1 ≤ L →
      (ratRootSpecializations g N).card ≤ A * L ^ D + B * (N / L) + B := by
  classical
  have hd1 : 1 ≤ g.natDegree := by omega
  let M : ℕ := (Finset.range g.natDegree).sup (fun k => (g.coeff k).natDegree)
  let k : ℕ := M + 1
  have hk1 : 1 ≤ k := Nat.succ_pos M
  -- Threshold `T₀` for simple real roots + Cauchy bound `C₀`.
  obtain ⟨T₀, hT₀_ge, hgY_ne⟩ := exists_simple_real_roots_threshold g hg_irr
  obtain ⟨C₀, hC₀_ge, hCauchy⟩ := exists_root_poly_bound g hg_monic hd1
  -- Smooth real root branches `y : Fin r₀ → ℝ → ℝ` on `(T₀, ∞)`.
  obtain ⟨r₀, y, hy_root, hy_cover, hy_deriv⟩ :=
    exists_smooth_real_branches g hg_monic hd1 hT₀_ge hgY_ne
  -- Apply Bézout dichotomy to `implicitDerivPoly g j` for every `j ∈ {0, …, k + 1}`.
  have hbez : ∀ j : Fin (k + 2), ∃ Tj : ℝ, 1 ≤ Tj ∧
      ((∀ t z : ℝ, Tj < t → evalReal g t z = 0 → evalReal (implicitDerivPoly g j.1) t z = 0) ∨
       (∀ t z : ℝ, Tj < t → evalReal g t z = 0 → evalReal (implicitDerivPoly g j.1) t z ≠ 0)) :=
    fun j => exists_bezout_dichotomy g (implicitDerivPoly g j.1) hg_irr
  choose Tj hTj_ge hTj_dich using hbez
  let T₁ : ℝ := max T₀ ((Finset.univ : Finset (Fin (k + 2))).sup'
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩ Tj)
  have hT₁_ge_T₀ : T₀ ≤ T₁ := le_max_left _ _
  have hT₁_ge_1 : 1 ≤ T₁ := le_trans hT₀_ge hT₁_ge_T₀
  have hT₁_ge_Tj : ∀ j : Fin (k + 2), Tj j ≤ T₁ := fun j =>
    le_trans (Finset.le_sup' Tj (Finset.mem_univ j)) (le_max_right _ _)
  -- For each branch `i : Fin r₀`, define its derivative tower `yD i j t`.
  let yD : Fin r₀ → ℕ → ℝ → ℝ := fun i j t =>
    evalReal (implicitDerivPoly g j) t (y i t) / (evalReal (derivY g) t (y i t)) ^ (2 * j)
  have hyD_zero : ∀ i t, yD i 0 t = y i t := fun i t => by
    simp only [yD, implicitDerivPoly, evalReal_X, Nat.mul_zero, pow_zero, div_one]
  have hyD_deriv : ∀ i j t, T₀ < t → HasDerivAt (yD i j) (yD i (j + 1) t) t := fun i j t ht =>
    hasDerivAt_implicitDeriv g (fun s hs => hgY_ne s (y i s) hs (hy_root i s hs))
      (fun s hs => hy_deriv i s hs) j ht
  have hyD_dich : ∀ (i : Fin r₀) (j : Fin (k + 2)),
      (∀ t > T₁, yD i j.1 t = 0) ∨ (∀ t > T₁, yD i j.1 t ≠ 0) := by
    intro i j
    rcases hTj_dich j with h0 | hnz
    · left
      intro t ht
      dsimp only [yD]
      rw [h0 t (y i t) (lt_of_le_of_lt (hT₁_ge_Tj j) ht) (hy_root i t (lt_of_le_of_lt hT₁_ge_T₀ ht)),
        zero_div]
    · right
      intro t ht
      dsimp only [yD]
      have ht₀ : T₀ < t := lt_of_le_of_lt hT₁_ge_T₀ ht
      have hnum : evalReal (implicitDerivPoly g j.1) t (y i t) ≠ 0 :=
        hnz t (y i t) (lt_of_le_of_lt (hT₁_ge_Tj j) ht) (hy_root i t ht₀)
      have hden : (evalReal (derivY g) t (y i t)) ^ (2 * j.1) ≠ 0 :=
        pow_ne_zero _ (hgY_ne t (y i t) ht₀ (hy_root i t ht₀))
      exact div_ne_zero hnum hden
  -- Iterated MVT decay along `j = 0, 1, …, k`: on `(2^j * T₁, ∞)`, `|yD i j t| ≤ C_j * t ^ (M - j)`.
  have hdecay_iter : ∀ (i : Fin r₀) (j : ℕ), j ≤ k →
      ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t > (2 : ℝ) ^ j * T₁, |yD i j t| ≤ Cj * t ^ ((M : ℤ) - (j : ℤ)) := by
    intro i j hj
    induction j with
    | zero =>
      refine ⟨C₀, le_trans zero_le_one hC₀_ge, fun t ht => ?_⟩
      rw [pow_zero, one_mul] at ht
      rw [hyD_zero]
      have ht1 : 1 ≤ t := le_of_lt (lt_of_le_of_lt hT₁_ge_1 ht)
      have ht₀ : T₀ < t := lt_of_le_of_lt hT₁_ge_T₀ ht
      simpa only [Nat.cast_zero, sub_zero, zpow_natCast] using hCauchy t (y i t) ht1 (hy_root i t ht₀)
    | succ j ih =>
      obtain ⟨Cj, hCj_nn, hCj_bound⟩ := ih (by omega)
      let Tj' : ℝ := (2 : ℝ) ^ j * T₁
      have hTj'_ge : T₁ ≤ Tj' := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        dsimp only [Tj']
        nlinarith
      have hTj'_ge1 : 1 ≤ Tj' := le_trans hT₁_ge_1 hTj'_ge
      have hmono : MonotoneOn (yD i (j + 1)) (Set.Ioi Tj') ∨ AntitoneOn (yD i (j + 1)) (Set.Ioi Tj') := by
        apply monotoneOn_or_antitoneOn_of_deriv_dichotomy
          (f' := yD i (j + 2))
          (fun t ht => hyD_deriv i (j + 1) t (lt_of_le_of_lt (le_trans hT₁_ge_T₀ hTj'_ge) ht))
          (fun t ht => (hyD_deriv i (j + 2) t (lt_of_le_of_lt (le_trans hT₁_ge_T₀ hTj'_ge) ht)).continuousAt.continuousWithinAt)
        rcases hyD_dich i ⟨j + 2, by omega⟩ with h0 | hnz
        · exact Or.inl fun t ht => h0 t (lt_of_le_of_lt hTj'_ge ht)
        · exact Or.inr fun t ht => hnz t (lt_of_le_of_lt hTj'_ge ht)
      obtain ⟨Cj', hCj'_nn, hCj'_bound⟩ := abs_deriv_le_zpow_of_monotone hTj'_ge1 hCj_nn
        (fun t ht => hyD_deriv i j t (lt_of_le_of_lt (le_trans hT₁_ge_T₀ hTj'_ge) ht))
        hCj_bound hmono
      refine ⟨Cj', hCj'_nn, fun t ht => ?_⟩
      have ht' : t > 2 * Tj' := by
        dsimp only [Tj']
        rw [pow_succ'] at ht
        linarith
      have hb := hCj'_bound t ht'
      have hexp : (M : ℤ) - (j : ℤ) - 1 = (M : ℤ) - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [hexp] at hb
  -- Specialize to `j = k = M + 1`: `T₂ = 2 ^ k * T₁`, `|yD i k t| ≤ Ck i / t` on `(T₂, ∞)`.
  let T₂ : ℝ := (2 : ℝ) ^ k * T₁
  have hT₂_ge_T₁ : T₁ ≤ T₂ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp only [T₂]; nlinarith
  have hT₂_ge_1 : 1 ≤ T₂ := le_trans hT₁_ge_1 hT₂_ge_T₁
  have hT₂_ge_T₀ : T₀ ≤ T₂ := le_trans hT₁_ge_T₀ hT₂_ge_T₁
  choose Ck hCk_nn hCk_bound using fun i : Fin r₀ => hdecay_iter i k (le_refl k)
  -- Per-branch counting bound for EVERY `i : Fin r₀`, EVERY `L ≥ 1`, EVERY `N`.
  let D : ℕ := (k + 1) * k
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.succ_pos k) hk1
  have hbranch_bound : ∀ i : Fin r₀, ∃ Ai Bi : ℕ, ∀ L N : ℕ, 1 ≤ L →
      ((Finset.Icc 1 N).filter fun t : ℕ => T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ)).card ≤
        Ai * L ^ D + Bi * (N / L) + Bi := by
    intro i
    rcases hyD_dich i ⟨k, by omega⟩ with hzero | hnz
    · -- Subcase A: `y^(k) ≡ 0` on `(T₂, ∞)` → at most `k - 1` integer values above `T₂`!
      obtain ⟨q, hq_deg, hq_eq⟩ := exists_poly_eq_of_iterated_deriv_eq_zero hk1 (yD i)
        (fun j hj x hx => hyD_deriv i j x (lt_of_le_of_lt hT₂_ge_T₀ hx))
        (fun x hx => hzero x (lt_of_le_of_lt hT₂_ge_T₁ hx))
      have hq_root : ∀ x > T₂, evalReal g x (q.eval x) = 0 := by
        intro x hx
        rw [← hq_eq x hx, hyD_zero]
        exact hy_root i x (lt_of_le_of_lt hT₂_ge_T₀ hx)
      refine ⟨0, k, fun L N _ => ?_⟩
      have hlt := card_int_values_poly_branch_le g hg_deg hg_irr hq_deg hq_root
        ((Finset.Icc 1 N).filter fun t : ℕ => T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ))
        (fun n hn => by
          obtain ⟨hT, z, hz⟩ := (Finset.mem_filter.mp hn).2
          exact ⟨hT, z, by rw [← hq_eq (n : ℝ) hT, hyD_zero, hz]⟩)
      omega
    · -- Subcase B: `y^(k)` nowhere zero on `(T₂, ∞)` and `|y^(k)(t)| ≤ Ck i / t`.
      let A_i : ℕ := Nat.ceil T₂ + Nat.ceil (Ck i) + 2
      refine ⟨A_i, k, fun L N hL => ?_⟩
      let X₀ : ℕ := A_i * L ^ D
      have hblock : ∀ a : ℕ, X₀ ≤ a →
          ((Finset.Ico a (a + L)).filter fun t : ℕ =>
            T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ)).card ≤ k := by
        intro a ha
        have hLD_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ D := by exact_mod_cast Nat.one_le_pow D L hL
        have ha_T : T₂ < (a : ℝ) := by
          have h1 : T₂ ≤ (Nat.ceil T₂ : ℝ) := Nat.le_ceil T₂
          have h2 : (Nat.ceil T₂ + 1 : ℝ) ≤ (A_i : ℝ) := by
            dsimp only [A_i]; push_cast; linarith
          have h3 : (A_i : ℝ) ≤ (X₀ : ℝ) := by
            dsimp only [X₀]; push_cast
            nlinarith [hLD_ge1]
          have h4 : (X₀ : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha
          linarith
        have ha_bound : Ck i * (L : ℝ) ^ D < (a : ℝ) := by
          have h1 : Ck i ≤ (Nat.ceil (Ck i) : ℝ) := Nat.le_ceil (Ck i)
          have h2 : (Nat.ceil (Ck i) : ℝ) + 1 ≤ (A_i : ℝ) := by
            dsimp only [A_i]; push_cast; linarith
          have h3 : (A_i : ℝ) * (L : ℝ) ^ D ≤ (a : ℝ) := by
            have : (X₀ : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha
            dsimp only [X₀] at this; push_cast at this; exact this
          nlinarith [hLD_ge1]
        have hdecay_div : ∀ x > T₂, |yD i k x| ≤ Ck i / x := by
          intro x hx
          have h1 := hCk_bound i x hx
          have hexp : (M : ℤ) - (k : ℤ) = -1 := by dsimp only [k]; omega
          rw [hexp, zpow_neg_one, ← div_eq_mul_inv] at h1
          exact h1
        exact card_block_le_of_iterated_deriv_decay hk1 hT₂_ge_1 (hCk_nn i) (yD i)
          (fun j _ x hx => hyD_deriv i j x (lt_of_le_of_lt hT₂_ge_T₀ hx))
          (fun x hx => hnz x (lt_of_le_of_lt hT₂_ge_T₁ hx))
          hdecay_div hL ha_T ha_bound
          ((Finset.Ico a (a + L)).filter fun t : ℕ =>
            T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ))
          (fun n hn => Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1)
          (fun n hn => by
            obtain ⟨_, z, hz⟩ := (Finset.mem_filter.mp hn).2
            exact ⟨z, by rw [hyD_zero, hz]⟩)
      have hcov := card_Icc_filter_le_of_block_bound
        (fun t : ℕ => T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ)) hL hblock N
      calc ((Finset.Icc 1 N).filter fun t : ℕ =>
              T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ)).card
          ≤ X₀ + k * (N / L + 1) := hcov
        _ = A_i * L ^ D + k * (N / L) + k := by dsimp only [X₀]; ring
  choose Ai Bi hABi using hbranch_bound
  let A : ℕ := ∑ i : Fin r₀, Ai i
  let B : ℕ := (Nat.ceil T₂ + 1) + ∑ i : Fin r₀, Bi i
  refine ⟨A, B, D, hD_pos, fun L N hL => ?_⟩
  let S := ratRootSpecializations g N
  let S_small := (Finset.Icc 1 N).filter fun t : ℕ => (t : ℝ) ≤ T₂
  have hcover : S ⊆ S_small ∪ (Finset.univ : Finset (Fin r₀)).biUnion
      (fun i => (Finset.Icc 1 N).filter fun t : ℕ =>
        T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ)) := by
    intro t ht
    obtain ⟨htIcc, q0, hq0⟩ := mem_ratRootSpecializations.mp ht
    by_cases hle : (t : ℝ) ≤ T₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htIcc, hle⟩)
    · push Not at hle
      -- By Rational Root Theorem (`exists_integer_of_is_root_of_monic`), `q0` is an integer `z : ℤ`.
      have hroot_int : Polynomial.aeval q0 (specializeInt g (t : ℤ)) = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        change ((specializeInt g (t : ℤ)).map (Int.castRingHom ℚ)).eval q0 = 0
        rw [← specializeRat_eq_map_specializeInt]
        exact hq0
      obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic
        (specializeInt_monic hg_monic (t : ℤ)) hroot_int
      have hroot_real : evalReal g (t : ℝ) (z : ℝ) = 0 := by
        unfold evalReal
        have hcast : ((t : ℕ) : ℝ) = ((t : ℤ) : ℝ) := by simp
        rw [hcast, specReal_intCast, Polynomial.eval_map]
        have hq0_eq : (z : ℝ) = (Rat.castHom ℝ) q0 := by
          rw [hz]; simp
        rw [hq0_eq, Polynomial.eval₂_hom, hq0, map_zero]
      obtain ⟨i, hi⟩ := hy_cover (t : ℝ) (z : ℝ) (lt_of_le_of_lt hT₂_ge_T₀ hle) hroot_real
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨htIcc, hle, z, hi⟩⟩)
  have hsmall_card : S_small.card ≤ Nat.ceil T₂ + 1 := by
    have hsub : S_small ⊆ Finset.range (Nat.ceil T₂ + 1) := fun t ht => by
      have hle : (t : ℝ) ≤ T₂ := (Finset.mem_filter.mp ht).2
      have hnat : t ≤ Nat.ceil T₂ := Nat.le_ceil T₂ |> fun hc => by
        exact_mod_cast le_trans hle hc
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hnat)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsum_branches :
      ((Finset.univ : Finset (Fin r₀)).biUnion
        (fun i => (Finset.Icc 1 N).filter fun t : ℕ =>
          T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ))).card ≤
      A * L ^ D + (∑ i : Fin r₀, Bi i) * (N / L) + (∑ i : Fin r₀, Bi i) := by
    calc _ ≤ ∑ i : Fin r₀, ((Finset.Icc 1 N).filter fun t : ℕ =>
              T₂ < (t : ℝ) ∧ ∃ z : ℤ, y i (t : ℝ) = (z : ℝ)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin r₀, (Ai i * L ^ D + Bi i * (N / L) + Bi i) :=
          Finset.sum_le_sum fun i _ => hABi i L N hL
      _ = A * L ^ D + (∑ i : Fin r₀, Bi i) * (N / L) + (∑ i : Fin r₀, Bi i) := by
          dsimp only [A]
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
  calc S.card ≤ S_small.card + ((Finset.univ : Finset (Fin r₀)).biUnion _).card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    _ ≤ (Nat.ceil T₂ + 1) + (A * L ^ D + (∑ i : Fin r₀, Bi i) * (N / L) + ∑ i : Fin r₀, Bi i) :=
        Nat.add_le_add hsmall_card hsum_branches
    _ ≤ A * L ^ D + B * (N / L) + B := by
        dsimp only [B]
        have h1 : (∑ i : Fin r₀, Bi i) * (N / L) ≤
            (Nat.ceil T₂ + 1 + ∑ i : Fin r₀, Bi i) * (N / L) :=
          Nat.mul_le_mul_right (N / L) (Nat.le_add_left _ _)
        omega

/-- **Quantitative `O(N^{1 - 1/(b+1)})` counting bound for rational roots of irreducible
`g(T, Y) ∈ ℤ[T][Y]` (`deg_Y ≥ 2`):**
There exist `b ≥ 1` and `C : ℕ` such that for every `N : ℕ`,
`(ratRootSpecializations g N).card ^ (b + 1) ≤ C * N ^ b`. -/
theorem card_rat_root_specializations_pow_le (g : ℤ[X][X]) (hg_monic : g.Monic)
    (hg_deg : 2 ≤ g.natDegree) (hg_irr : Irreducible (toRatFuncPoly g)) :
    ∃ b C : ℕ, 1 ≤ b ∧ ∀ N : ℕ, (ratRootSpecializations g N).card ^ (b + 1) ≤ C * N ^ b := by
  classical
  obtain ⟨A, B, D, hD, hbound⟩ := exists_block_counting_bound g hg_monic hg_deg hg_irr
  let C : ℕ := (3 * (A + B + 1) * 2) ^ (D + 1)
  refine ⟨D, C, hD, fun N => ?_⟩
  let S := ratRootSpecializations g N
  by_cases hN0 : N = 0
  · subst hN0
    have hS0 : S.card = 0 := by simp [S, ratRootSpecializations]
    rw [hS0, zero_pow (Nat.succ_ne_zero D)]
    exact Nat.zero_le _
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
  -- Choose `L ≥ 1` with `L ^ (D + 1) ≤ N < (L + 1) ^ (D + 1)`.
  have hex : ∃ m : ℕ, N < (m + 1) ^ (D + 1) := by
    refine ⟨N, ?_⟩
    calc N < N + 1 := Nat.lt_succ_self N
      _ = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ (D + 1) := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
  let L : ℕ := Nat.find hex
  have hL_spec : N < (L + 1) ^ (D + 1) := Nat.find_spec hex
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, zero_add, one_pow] at hL_spec
    omega
  have hL_pow_le : L ^ (D + 1) ≤ N := by
    have hnot := Nat.find_min hex (Nat.sub_lt hL_pos zero_lt_one)
    rw [Nat.sub_add_cancel hL_pos] at hnot
    omega
  have h2L : N < (2 * L) ^ (D + 1) := by
    calc N < (L + 1) ^ (D + 1) := hL_spec
      _ ≤ (2 * L) ^ (D + 1) := Nat.pow_le_pow_left (by omega) (D + 1)
  -- Bound each of `L ^ D`, `N / L`, and `1` when raised to `(D + 1)`.
  have h1 : (L ^ D) ^ (D + 1) ≤ N ^ D := by
    rw [← pow_mul, mul_comm D (D + 1), pow_mul]
    exact Nat.pow_le_pow_left hL_pow_le D
  have h2 : (N / L) ^ (D + 1) ≤ 2 ^ (D + 1) * N ^ D := by
    have hmul : N * (N / L) ^ (D + 1) ≤ N * (2 ^ (D + 1) * N ^ D) := by
      calc N * (N / L) ^ (D + 1)
          ≤ (2 * L) ^ (D + 1) * (N / L) ^ (D + 1) :=
            Nat.mul_le_mul_right _ (le_of_lt h2L)
        _ = 2 ^ (D + 1) * (L * (N / L)) ^ (D + 1) := by rw [mul_pow, mul_assoc, ← mul_pow]
        _ ≤ 2 ^ (D + 1) * N ^ (D + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le N L) (D + 1))
        _ = N * (2 ^ (D + 1) * N ^ D) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul hN_pos
  have h3 : 1 ≤ N ^ D := Nat.one_le_pow D N hN_pos
  -- Bound `S.card ≤ (A + B + 1) * 3 * max (L^D) (max (N/L) 1)` and raise to `(D + 1)`.
  have hcard_le : S.card ≤ A * L ^ D + B * (N / L) + B := hbound L N hL_pos
  let M_max : ℕ := max (L ^ D) (max (N / L) 1)
  have hcard_M : S.card ≤ 3 * (A + B + 1) * M_max := by
    have hm1 : L ^ D ≤ M_max := le_max_left _ _
    have hm2 : N / L ≤ M_max := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm3 : 1 ≤ M_max := le_trans (le_max_right _ _) (le_max_right _ _)
    calc S.card ≤ A * L ^ D + B * (N / L) + B * 1 := by simpa using hcard_le
      _ ≤ A * M_max + B * M_max + B * M_max :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A hm1) (Nat.mul_le_mul_left B hm2))
            (Nat.mul_le_mul_left B hm3)
      _ = (A + B + B) * M_max := by ring
      _ ≤ 3 * (A + B + 1) * M_max := Nat.mul_le_mul_right M_max (by omega)
  have hM_pow : M_max ^ (D + 1) ≤ 2 ^ (D + 1) * N ^ D := by
    dsimp only [M_max]
    rcases le_total (L ^ D) (max (N / L) 1) with hle1 | hle1
    · rw [max_eq_right hle1]
      rcases le_total (N / L) 1 with hle2 | hle2
      · rw [max_eq_right hle2, one_pow]
        exact le_trans h3 (Nat.le_mul_of_pos_left _ (by positivity))
      · rw [max_eq_left hle2]
        exact h2
    · rw [max_eq_left hle1]
      exact le_trans h1 (Nat.le_mul_of_pos_left _ (by positivity))
  calc S.card ^ (D + 1)
      ≤ (3 * (A + B + 1) * M_max) ^ (D + 1) := Nat.pow_le_pow_left hcard_M (D + 1)
    _ = (3 * (A + B + 1)) ^ (D + 1) * M_max ^ (D + 1) := mul_pow _ _ _
    _ ≤ (3 * (A + B + 1)) ^ (D + 1) * (2 ^ (D + 1) * N ^ D) := Nat.mul_le_mul_left _ hM_pow
    _ = C * N ^ D := by dsimp only [C]; rw [← mul_assoc, ← mul_pow]

/-- **Density-zero corollary:** For any monic `g ∈ ℤ[T][Y]` of degree `≥ 2` irreducible over `ℚ(T)`
and any `q : ℕ`, eventually `q * (ratRootSpecializations g N).card ≤ N`. -/
theorem exists_card_rat_root_specializations_mul_le (g : ℤ[X][X]) (hg_monic : g.Monic)
    (hg_deg : 2 ≤ g.natDegree) (hg_irr : Irreducible (toRatFuncPoly g)) (q : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → q * (ratRootSpecializations g N).card ≤ N := by
  obtain ⟨b, C, hb, hpow⟩ := card_rat_root_specializations_pow_le g hg_monic hg_deg hg_irr
  refine ⟨C * q ^ (b + 1) + 1, fun N hN => ?_⟩
  by_contra hlt
  push Not at hlt
  have hN_pos : 0 < N := by omega
  have h1 : N ^ (b + 1) < (q * (ratRootSpecializations g N).card) ^ (b + 1) :=
    Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero b)
  rw [mul_pow] at h1
  have h2 : q ^ (b + 1) * (ratRootSpecializations g N).card ^ (b + 1) ≤ q ^ (b + 1) * (C * N ^ b) :=
    Nat.mul_le_mul_left _ (hpow N)
  have h3 : q ^ (b + 1) * (C * N ^ b) < N ^ (b + 1) := by
    have hltN : C * q ^ (b + 1) < N := by omega
    calc q ^ (b + 1) * (C * N ^ b)
        = (C * q ^ (b + 1)) * N ^ b := by ring
      _ < N * N ^ b := Nat.mul_lt_mul_of_pos_right hltN (Nat.pow_pos hN_pos)
      _ = N ^ (b + 1) := (pow_succ' N b).symm
  omega

/-- **Milestone 2 (1-Variable Hilbert's Irreducibility Theorem over `ℚ`, quantitative form).**
For any finite set `F` of monic polynomials `f(T, X) ∈ ℤ[T][X]` with `1 ≤ f.natDegree` and
`Irreducible (toRatFuncPoly f)`, any nonzero exclusion polynomial `E(T) ∈ ℤ[T]`, and any
threshold `B : ℕ`, there exists an integer `t₀ > B` with `E(t₀) ≠ 0` such that every
`specializeRat f t₀` is irreducible in `ℚ[X]`. -/
theorem exists_hilbert_specialization_gt (F : Finset ℤ[X][X])
    (hF : ∀ f ∈ F, f.Monic ∧ 1 ≤ f.natDegree ∧ Irreducible (toRatFuncPoly f))
    (E : ℤ[X]) (hE : E ≠ 0) (B : ℕ) :
    ∃ t₀ : ℕ, B < t₀ ∧ E.eval (t₀ : ℤ) ≠ 0 ∧
      ∀ f ∈ F, Irreducible (specializeRat f (t₀ : ℤ)) := by
  classical
  -- Stage 2A: replace each `f ∈ F` by its finite set of monic irreducible degree-`≥ 2` resolvent factors.
  have hres : ∀ f : F, ∃ Gf : Finset ℤ[X][X],
      (∀ g ∈ Gf, g.Monic ∧ 2 ≤ g.natDegree ∧ Irreducible (toRatFuncPoly g)) ∧
      ∀ t₀ : ℤ, (∀ g ∈ Gf, ∀ y : ℚ, ¬ (specializeRat g t₀).IsRoot y) →
        Irreducible (specializeRat f.1 t₀) := fun f =>
    exists_resolvent_factors_of_irreducible f.1 (hF f.1 f.2).1 (hF f.1 f.2).2.1 (hF f.1 f.2).2.2
  choose Gf hGf_prop hGf_irr using hres
  let Gall : Finset ℤ[X][X] := (Finset.univ : Finset F).biUnion Gf
  have hGall_prop : ∀ g ∈ Gall, g.Monic ∧ 2 ≤ g.natDegree ∧ Irreducible (toRatFuncPoly g) := by
    intro g hg
    obtain ⟨f, -, hgf⟩ := Finset.mem_biUnion.mp hg
    exact hGf_prop f g hgf
  -- Stage 2B: each `g ∈ Gall` has density `< 1 / q` where `q = 2 * Gall.card + 2`.
  let q : ℕ := 2 * Gall.card + 2
  have hN₀_ex : ∀ g : Gall, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      q * (ratRootSpecializations g.1 N).card ≤ N := fun g =>
    exists_card_rat_root_specializations_mul_le g.1
      (hGall_prop g.1 g.2).1 (hGall_prop g.1 g.2).2.1 (hGall_prop g.1 g.2).2.2 q
  choose N₀ hN₀ using hN₀_ex
  let N_max : ℕ := (Finset.univ : Finset Gall).sup N₀
  let N : ℕ := max N_max (2 * (B + E.natDegree + 1))
  have hN_ge : ∀ g : Gall, N₀ g ≤ N := fun g =>
    le_trans (Finset.le_sup (f := N₀) (Finset.mem_univ g)) (le_max_left _ _)
  have hN_big : 2 * (B + E.natDegree + 1) ≤ N := le_max_right _ _
  -- Count all bad `t ∈ [1, N]`.
  let badB : Finset ℕ := (Finset.Icc 1 N).filter fun t => t ≤ B
  let badE : Finset ℕ := (Finset.Icc 1 N).filter fun t => E.eval (t : ℤ) = 0
  let badG : Finset ℕ := (Finset.univ : Finset Gall).biUnion fun g => ratRootSpecializations g.1 N
  have hbadB_le : badB.card ≤ B := by
    have hsub : badB ⊆ Finset.Icc 1 B := fun t ht =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1,
        (Finset.mem_filter.mp ht).2⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hbadE_le : badE.card ≤ E.natDegree := by
    have hsub : badE.image (fun t : ℕ => (t : ℤ)) ⊆ E.roots.toFinset := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE).mpr (Finset.mem_filter.mp ht).2)
    calc badE.card = (badE.image (fun t : ℕ => (t : ℤ))).card :=
          (Finset.card_image_of_injective badE Nat.cast_injective).symm
      _ ≤ E.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ E.roots.card := Multiset.toFinset_card_le _
      _ ≤ E.natDegree := Polynomial.card_roots' E
  have hbadG_le : q * badG.card ≤ Gall.card * N := by
    calc q * badG.card
        ≤ q * ∑ g : Gall, (ratRootSpecializations g.1 N).card :=
          Nat.mul_le_mul_left q Finset.card_biUnion_le
      _ = ∑ g : Gall, q * (ratRootSpecializations g.1 N).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _g : Gall, N := Finset.sum_le_sum fun g _ => hN₀ g N (hN_ge g)
      _ = Gall.card * N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hbadG_half : 2 * badG.card ≤ N := by
    have h1 : (2 * Gall.card + 2) * badG.card ≤ Gall.card * N := hbadG_le
    nlinarith
  let badAll : Finset ℕ := badB ∪ (badE ∪ badG)
  have hbadAll_lt : badAll.card < (Finset.Icc 1 N).card := by
    have hcard_Icc : (Finset.Icc 1 N).card = N := by simp
    rw [hcard_Icc]
    have hle : badAll.card ≤ badB.card + badE.card + badG.card := by
      have h1 : badAll.card ≤ badB.card + (badE ∪ badG).card := Finset.card_union_le badB (badE ∪ badG)
      have h2 : (badE ∪ badG).card ≤ badE.card + badG.card := Finset.card_union_le badE badG
      omega
    omega
  obtain ⟨t₀, ht₀_mem, ht₀_notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadAll_lt
  refine ⟨t₀, ?_, ?_, ?_⟩
  · by_contra hle
    exact ht₀_notBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht₀_mem, by omega⟩))
  · intro hE0
    exact ht₀_notBad (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨ht₀_mem, hE0⟩)))
  · intro f hf
    apply hGf_irr ⟨f, hf⟩ (t₀ : ℤ)
    intro g hg y hy
    have hgGall : g ∈ Gall := Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, hg⟩
    exact ht₀_notBad (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨g, hgGall⟩, Finset.mem_univ _,
        mem_ratRootSpecializations.mpr ⟨ht₀_mem, y, hy⟩⟩)))

/-- **Milestone 2 (1-Variable Hilbert's Irreducibility Theorem over `ℚ`, infinitude form).**
For any finite set `F` of monic polynomials `f(T, X) ∈ ℤ[T][X]` with `1 ≤ f.natDegree` and
`Irreducible (toRatFuncPoly f)`, and any nonzero exclusion polynomial `E(T) ∈ ℤ[T]`, there exist
infinitely many `t₀ ∈ ℤ` with `E(t₀) ≠ 0` such that every `specializeRat f t₀` is irreducible
in `ℚ[X]`. -/
theorem hilbert_irreducibility_rat (F : Finset ℤ[X][X])
    (hF : ∀ f ∈ F, f.Monic ∧ 1 ≤ f.natDegree ∧ Irreducible (toRatFuncPoly f))
    (E : ℤ[X]) (hE : E ≠ 0) :
    {t₀ : ℤ | E.eval t₀ ≠ 0 ∧ ∀ f ∈ F, Irreducible (specializeRat f t₀)}.Infinite := by
  intro hfin
  let S : Finset ℤ := hfin.toFinset
  let B : ℕ := if hne : S.Nonempty then (S.max' hne).toNat + 1 else 0
  obtain ⟨t₀, ht₀_gt, ht₀_E, ht₀_irr⟩ := exists_hilbert_specialization_gt F hF E hE B
  have hmem : (t₀ : ℤ) ∈ S := hfin.mem_toFinset.mpr ⟨ht₀_E, ht₀_irr⟩
  have hne : S.Nonempty := ⟨(t₀ : ℤ), hmem⟩
  have hle : (t₀ : ℤ) ≤ S.max' hne := Finset.le_max' S (t₀ : ℤ) hmem
  have hBeq : B = (S.max' hne).toNat + 1 := dite_eq_left_of_eq_true (eq_true hne)
  omega

/-- Equivalent version of `hilbert_irreducibility_rat` taking irreducibility in `ℤ[T][X]` directly
(via Gauss's lemma `monic_irreducible_iff_toRatFuncPoly`). -/
theorem hilbert_irreducibility_int (F : Finset ℤ[X][X])
    (hF : ∀ f ∈ F, f.Monic ∧ 1 ≤ f.natDegree ∧ Irreducible f)
    (E : ℤ[X]) (hE : E ≠ 0) :
    {t₀ : ℤ | E.eval t₀ ≠ 0 ∧ ∀ f ∈ F, Irreducible (specializeRat f t₀)}.Infinite :=
  hilbert_irreducibility_rat F
    (fun f hf => ⟨(hF f hf).1, (hF f hf).2.1,
      (monic_irreducible_iff_toRatFuncPoly (hF f hf).1).mp (hF f hf).2.2⟩)
    E hE

/-- Monic scaling of an arbitrary polynomial `f ∈ ℤ[T][X]` of degree `n = f.natDegree` by its
leading coefficient `a = f.leadingCoeff`:
`monicScale f = X^n + ∑_{k < n} a^{n - 1 - k} f_k X^k ∈ ℤ[T][X]`. -/
private noncomputable def monicScale (f : ℤ[X][X]) : ℤ[X][X] :=
  X ^ f.natDegree +
    ∑ k : Fin f.natDegree,
      Polynomial.monomial k.1 (f.leadingCoeff ^ (f.natDegree - 1 - k.1) * f.coeff k.1)

private theorem monicScale_monic (f : ℤ[X][X]) : (monicScale f).Monic :=
  Polynomial.monic_X_pow_add (degree_sum_monomial_lt _)

private theorem monicScale_natDegree (f : ℤ[X][X]) : (monicScale f).natDegree = f.natDegree := by
  apply Polynomial.natDegree_eq_of_degree_eq_some
  unfold monicScale
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow f.natDegree
  · rw [Polynomial.degree_X_pow]; exact degree_sum_monomial_lt _

/-- For any field `K` and ring hom `φ : ℤ[T] →+* K` with `φ (f.leadingCoeff) ≠ 0` (`1 ≤ deg f`),
`f.map φ` is irreducible in `K[X]` if and only if `(monicScale f).map φ` is irreducible in `K[X]`. -/
private theorem irreducible_map_iff_monicScale {K : Type*} [Field K] (φ : ℤ[X] →+* K)
    (f : ℤ[X][X]) (hdeg : 1 ≤ f.natDegree) (hlc : φ f.leadingCoeff ≠ 0) :
    Irreducible (f.map φ) ↔ Irreducible ((monicScale f).map φ) := by
  let n := f.natDegree
  let a : K := φ f.leadingCoeff
  have ha : a ≠ 0 := hlc
  -- Consider the `K`-algebra automorphism `ψ : K[X] ≃ₐ[K] K[X]` sending `X ↦ a * X`.
  let ψ : K[X] ≃ₐ[K] K[X] :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.C a * X))
      (Polynomial.aeval (Polynomial.C a⁻¹ * X))
      (by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, ← mul_assoc, Polynomial.algebraMap_eq, ← map_mul, inv_mul_cancel₀ ha,
          map_one, one_mul])
      (by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, ← mul_assoc, Polynomial.algebraMap_eq, ← map_mul, mul_inv_cancel₀ ha,
          map_one, one_mul])
  -- Check `ψ ((monicScale f).map φ) = C (a ^ (n - 1)) * f.map φ`.
  have hψ_eq : ψ ((monicScale f).map φ) = Polynomial.C (a ^ (n - 1)) * f.map φ := by
    have hf_sum : f = Polynomial.monomial n f.leadingCoeff +
        ∑ k : Fin n, Polynomial.monomial k.1 (f.coeff k.1) := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.finsetSum_coeff]
      by_cases hk : k < n
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_gt hk)), zero_add]
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
        · rw [Polynomial.coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · intro b _ hb
          rw [Polynomial.coeff_monomial,
            ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) h
      · by_cases hkn : k = n
        · subst hkn
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Finset.sum_eq_zero, add_zero]
          · rfl
          · intro b _
            rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt b.2))]
        · have hgt : n < k := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hkn)), Finset.sum_eq_zero, add_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) hgt
          · intro b _
            rw [Polynomial.coeff_monomial,
              ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt (lt_trans b.2 hgt)))]
    have hlhs : ψ ((monicScale f).map φ) =
        Polynomial.C (a ^ n) * X ^ n +
        ∑ k : Fin n, Polynomial.C (a ^ (n - 1) * φ (f.coeff k.1)) * X ^ k.1 := by
      unfold monicScale
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        map_add, map_pow, map_sum]
      have hX : ψ X = Polynomial.C a * X := Polynomial.aeval_X _
      rw [hX, mul_pow, ← map_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX,
        mul_pow, ← map_pow]
      have hC : ψ (Polynomial.C (φ (f.leadingCoeff ^ (n - 1 - k.1) * f.coeff k.1))) =
          Polynomial.C (a ^ (n - 1 - k.1) * φ (f.coeff k.1)) := by
        change Polynomial.aeval (Polynomial.C a * X) (Polynomial.C _) = _
        rw [Polynomial.aeval_C, map_mul, map_pow]
        rfl
      rw [hC, ← mul_assoc, ← map_mul]
      congr 2
      have hexp : a ^ (n - 1 - k.1) * a ^ k.1 = a ^ (n - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc a ^ (n - 1 - k.1) * φ (f.coeff k.1) * a ^ k.1
          = (a ^ (n - 1 - k.1) * a ^ k.1) * φ (f.coeff k.1) := by ring
        _ = a ^ (n - 1) * φ (f.coeff k.1) := by rw [hexp]
    rw [hlhs]
    conv_rhs => rw [hf_sum]
    rw [Polynomial.map_add, Polynomial.map_monomial, Polynomial.map_sum, mul_add, Finset.mul_sum]
    congr 1
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, ← pow_succ,
        Nat.sub_add_cancel hdeg]
    · apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul]
  have hu : IsUnit (Polynomial.C (a ^ (n - 1)) : K[X]) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)).map Polynomial.C
  have hassoc : Associated (Polynomial.C (a ^ (n - 1)) * f.map φ) (f.map φ) :=
    associated_unit_mul_left (f.map φ) (Polynomial.C (a ^ (n - 1))) hu
  constructor
  · intro hirr
    have h1 : Irreducible (Polynomial.C (a ^ (n - 1)) * f.map φ) := hassoc.irreducible_iff.mpr hirr
    rw [← hψ_eq] at h1
    exact (MulEquiv.irreducible_iff ψ.toMulEquiv).mp h1
  · intro hirr
    have h1 : Irreducible (ψ ((monicScale f).map φ)) :=
      (MulEquiv.irreducible_iff ψ.toMulEquiv).mpr hirr
    rw [hψ_eq] at h1
    exact hassoc.irreducible_iff.mp h1

/-- **General 1-Variable Hilbert's Irreducibility Theorem over `ℚ` (no monicity assumption):**
For any finite set `F` of polynomials `f(T, X) ∈ ℤ[T][X]` with `1 ≤ f.natDegree` and
`Irreducible (toRatFuncPoly f)`, and any nonzero exclusion polynomial `E(T) ∈ ℤ[T]`, there exist
infinitely many `t₀ ∈ ℤ` with `E(t₀) ≠ 0` such that every `specializeRat f t₀` is irreducible
in `ℚ[X]`. -/
theorem hilbert_irreducibility_rat_general (F : Finset ℤ[X][X])
    (hF : ∀ f ∈ F, 1 ≤ f.natDegree ∧ Irreducible (toRatFuncPoly f))
    (E : ℤ[X]) (hE : E ≠ 0) :
    {t₀ : ℤ | E.eval t₀ ≠ 0 ∧ ∀ f ∈ F, Irreducible (specializeRat f t₀)}.Infinite := by
  classical
  let F' : Finset ℤ[X][X] := F.image monicScale
  let E' : ℤ[X] := E * ∏ f ∈ F, f.leadingCoeff
  have hE'_ne : E' ≠ 0 := by
    refine mul_ne_zero hE (Finset.prod_ne_zero_iff.mpr fun f hf => ?_)
    have hne : f ≠ 0 := fun h0 => by have := (hF f hf).1; rw [h0, Polynomial.natDegree_zero] at this; omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have hF' : ∀ g ∈ F', g.Monic ∧ 1 ≤ g.natDegree ∧ Irreducible (toRatFuncPoly g) := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    have hflc : intPolyToRatFunc f.leadingCoeff ≠ 0 := by
      have hne : f ≠ 0 := fun h0 => by have := (hF f hf).1; rw [h0, Polynomial.natDegree_zero] at this; omega
      intro h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hne
        (intPolyToRatFunc_injective (by rw [h0, map_zero]))
    refine ⟨monicScale_monic f, by rw [monicScale_natDegree]; exact (hF f hf).1, ?_⟩
    exact (irreducible_map_iff_monicScale intPolyToRatFunc f (hF f hf).1 hflc).mp (hF f hf).2
  have hinf := hilbert_irreducibility_rat F' hF' E' hE'_ne
  refine hinf.mono fun t₀ ht₀ => ?_
  have hE'eval : E.eval t₀ * ∏ f ∈ F, f.leadingCoeff.eval t₀ ≠ 0 := by
    have h := ht₀.1
    dsimp only [E'] at h
    rwa [Polynomial.eval_mul, Polynomial.eval_prod] at h
  refine ⟨left_ne_zero_of_mul hE'eval, fun f hf => ?_⟩
  have hlc_eval : f.leadingCoeff.eval t₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hE'eval) f hf
  have hlc_rat : evalIntToRat t₀ f.leadingCoeff ≠ 0 := Int.cast_ne_zero.mpr hlc_eval
  exact (irreducible_map_iff_monicScale (evalIntToRat t₀) f (hF f hf).1 hlc_rat).mpr
    (ht₀.2 (monicScale f) (Finset.mem_image_of_mem monicScale hf))

/-! ## Section 5: Milestone 3 — Main Bridge, Regular Realizations, Linearly Disjoint Specialization & Direct Powers -/

/-! ### 5.1 Main Specialization Bridge -/

/-- **Main Bridge Theorem (Hilbert's Irreducibility Specialization):**
Every finite group `G` that is realizable as a Galois group over `RatFunc ℚ` is realizable as a
Galois group over `ℚ`. -/
theorem isRealizable_of_ratFunc_realizable {G : Type v} [Group G] [Finite G]
    (hG : IsRealizable (RatFunc ℚ) G) : IsRealizable ℚ G := by
  obtain ⟨r⟩ := hG.exists_realization
  obtain ⟨P, E, hPm, hPd, hPi, hEn, hspec⟩ := exists_specialization_model r
  have hdeg_pos : 1 ≤ P.natDegree := by
    rw [hPd]
    exact Nat.card_pos (α := G)
  obtain ⟨t₀, -, ht₀_E, ht₀_irr⟩ :=
    exists_hilbert_specialization_gt {P}
      (fun f hf => by
        rw [Finset.mem_singleton.mp hf]
        exact ⟨hPm, hdeg_pos, hPi⟩)
      E hEn 0
  exact ⟨hspec (t₀ : ℤ) ht₀_E (ht₀_irr P (Finset.mem_singleton_self P))⟩

/-! ### 5.2 Regular Galois Realizations -/

/-- A Galois realization `r` of `G` over `RatFunc K` is **regular** over `K` if `K` is
algebraically closed in `r.L`: every element of `r.L` that is algebraic over `K` (via
`K → RatFunc K → r.L`) lies in the image of `K → r.L`. -/
def GaloisRealization.IsRegular {K : Type u} {G : Type v} [Field K] [Group G]
    (r : GaloisRealization (RatFunc K) G) : Prop :=
  letI : Field r.L := r.to_field
  letI : Algebra (RatFunc K) r.L := r.to_algebra
  letI : Algebra K r.L := Algebra.compHom r.L (algebraMap K (RatFunc K))
  ∀ x : r.L, IsAlgebraic K x → x ∈ Set.range (algebraMap K r.L)

/-- There exists a regular Galois realization of `G` over `K(T)`. -/
class IsRegularRealizable (K : Type u) (G : Type v) [Field K] [Group G] : Prop where
  exists_regular_realization : ∃ r : GaloisRealization (RatFunc K) G, r.IsRegular

/-- Every regular Galois realization over `K(T)` is in particular a Galois realization over `K(T)`. -/
theorem isRealizable_ratFunc_of_isRegularRealizable {K : Type u} {G : Type v}
    [Field K] [Group G] (hG : IsRegularRealizable K G) : IsRealizable (RatFunc K) G :=
  let ⟨r, _⟩ := hG.exists_regular_realization
  ⟨⟨r⟩⟩

/-- Every finite group regularly realizable over `ℚ(T)` is realizable over `ℚ`. -/
theorem isRealizable_of_isRegularRealizable {G : Type v} [Group G] [Finite G]
    (hG : IsRegularRealizable ℚ G) : IsRealizable ℚ G :=
  isRealizable_of_ratFunc_realizable (isRealizable_ratFunc_of_isRegularRealizable hG)

/-- The trivial group is regularly realizable over `K(T)` for every field `K`. -/
theorem isRegularRealizable_trivial {K : Type u} {G : Type v} [Field K] [Group G]
    [Subsingleton G] : IsRegularRealizable K G := by
  letI : Unique G := uniqueOfSubsingleton 1
  letI : Unique (RatFunc K ≃ₐ[RatFunc K] RatFunc K) := uniqueOfSubsingleton 1
  let r : GaloisRealization (RatFunc K) G :=
    { L := RatFunc K
      to_field := inferInstance
      to_algebra := Algebra.id (RatFunc K)
      to_isGalois := IsGalois.self (RatFunc K)
      iso := MulEquiv.ofUnique }
  refine ⟨⟨r, ?_⟩⟩
  intro x hx
  by_contra hnot
  have hnotC : ¬ ∃ c : K, x = RatFunc.C c := by
    rintro ⟨c, rfl⟩
    exact hnot ⟨c, rfl⟩
  exact RatFunc.transcendental_of_ne_C (f := x) hnotC hx

/-- Regular realizability transfers across a group isomorphism `G ≃* H`. -/
theorem isRegularRealizable_of_mulEquiv {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H] (e : G ≃* H) (hG : IsRegularRealizable K G) :
    IsRegularRealizable K H := by
  obtain ⟨r, hreg⟩ := hG.exists_regular_realization
  exact ⟨⟨r.ofMulEquiv e, hreg⟩⟩

/-- Regular realizability passes to quotients `G ⧸ N` of finite groups (since `K` remains
algebraically closed in every intermediate field of `r.L / RatFunc K`). -/
theorem isRegularRealizable_quotient {K : Type u} {G : Type v}
    [Field K] [Group G] [Finite G] (N : Subgroup G) [hN : N.Normal]
    (hG : IsRegularRealizable K G) : IsRegularRealizable K (G ⧸ N) := by
  obtain ⟨r, hreg⟩ := hG.exists_regular_realization
  refine ⟨⟨r.quotient N, ?_⟩⟩
  dsimp only [GaloisRealization.IsRegular, GaloisRealization.quotient]
  letI : Field r.L := r.to_field
  letI : Algebra (RatFunc K) r.L := r.to_algebra
  letI : IsGalois (RatFunc K) r.L := r.to_isGalois
  letI : Algebra K r.L := Algebra.compHom r.L (algebraMap K (RatFunc K))
  let N' : Subgroup (r.L ≃ₐ[RatFunc K] r.L) := N.map r.iso.toMonoidHom
  let E := IntermediateField.fixedField N'
  letI : Algebra K E := Algebra.compHom E (algebraMap K (RatFunc K))
  intro x hx
  have hxL : IsAlgebraic K (x.1 : r.L) := by
    obtain ⟨p, hp_ne, hp0⟩ := hx
    refine ⟨p, hp_ne, ?_⟩
    have hval := congrArg (E.val : E →+* r.L) hp0
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hval
    rw [Polynomial.aeval_def]
    exact hval
  obtain ⟨c, hc⟩ := hreg (x.1 : r.L) hxL
  exact ⟨c, Subtype.ext hc⟩

/-- Regular realizability passes along any surjective homomorphism from a finite group. -/
theorem isRegularRealizable_of_surjective {K : Type u} {G : Type v} {H : Type w}
    [Field K] [Group G] [Group H] [Finite G] (f : G →* H) (hf : Function.Surjective f)
    (hG : IsRegularRealizable K G) : IsRegularRealizable K H :=
  isRegularRealizable_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)
    (isRegularRealizable_quotient f.ker hG)

/-! ### 5.3 Companion-matrix norm polynomial `Q_c(T, X) = det(P(T, X·I - c·C_m))` -/

/-- Companion matrix of a monic polynomial `m ∈ ℤ[Z]` of degree `d = m.natDegree`. -/
private noncomputable def compMat (m : ℤ[X]) : Matrix (Fin m.natDegree) (Fin m.natDegree) ℤ :=
  fun i j =>
    if i.1 + 1 < m.natDegree then
      if j.1 = i.1 + 1 then 1 else 0
    else
      -m.coeff j.1

/-- Eigenvector identity for the companion matrix: if `m ∈ ℤ[Z]` is monic of degree `d ≥ 1` and
`m(b) = 0` in a commutative ring `R`, then `C_m * (1, b, …, b^{d-1})^T = b • (1, b, …, b^{d-1})^T`. -/
private theorem compMat_mulVec_pow {R : Type*} [CommRing R] (m : ℤ[X]) (hm : m.Monic)
    (_hd : 1 ≤ m.natDegree) (b : R) (hb : m.eval₂ (Int.castRingHom R) b = 0) :
    ((compMat m).map (Int.castRingHom R)).mulVec (fun i : Fin m.natDegree => b ^ i.1) =
      b • (fun i : Fin m.natDegree => b ^ i.1) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, eq_intCast]
  by_cases hi : i.1 + 1 < m.natDegree
  · have hrow : ∀ j : Fin m.natDegree,
        ((compMat m i j : ℤ) : R) * b ^ j.1 =
          if j = ⟨i.1 + 1, hi⟩ then b ^ (i.1 + 1) else 0 := by
      intro j
      dsimp only [compMat]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
      by_cases hj : j.1 = i.1 + 1
      · have hjeq : j = ⟨i.1 + 1, hi⟩ := Fin.ext hj
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true hjeq),
          Int.cast_one, one_mul, hj]
      · have hjne : j ≠ ⟨i.1 + 1, hi⟩ := fun h => hj (congrArg Fin.val h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false hjne),
          Int.cast_zero, zero_mul]
    simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_succ']
  · have hilast : i.1 + 1 = m.natDegree := by omega
    have hrow : ∀ j : Fin m.natDegree,
        ((compMat m i j : ℤ) : R) * b ^ j.1 = -((m.coeff j.1 : ℤ) : R) * b ^ j.1 := by
      intro j
      dsimp only [compMat]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hi), Int.cast_neg]
    simp only [hrow]
    have heval : b ^ m.natDegree + ∑ j : Fin m.natDegree, ((m.coeff j.1 : ℤ) : R) * b ^ j.1 = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm] at hb
      rw [hm.coeff_natDegree, map_one, one_mul] at hb
      rw [Fin.sum_univ_eq_sum_range (fun k => ((m.coeff k : ℤ) : R) * b ^ k)]
      exact hb
    have hsum_neg : (∑ j : Fin m.natDegree, -((m.coeff j.1 : ℤ) : R) * b ^ j.1) =
        -(∑ j : Fin m.natDegree, ((m.coeff j.1 : ℤ) : R) * b ^ j.1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum_neg, ← pow_succ', hilast]
    exact (eq_neg_of_add_eq_zero_left heval).symm

/-- The matrix `X · I_d - c · C_m` over `ℤ[T][X]`. -/
private noncomputable def shiftMat (m : ℤ[X]) (c : ℤ) :
    Matrix (Fin m.natDegree) (Fin m.natDegree) ℤ[X][X] :=
  Matrix.diagonal (fun _ => (Polynomial.X : ℤ[X][X])) -
    (compMat m).map (fun z => Polynomial.C (Polynomial.C (c * z)))

/-- The polynomial matrix `P(T, X · I_d - c · C_m)` over `ℤ[T][X]`. -/
private noncomputable def evalMat (P : ℤ[X][X]) (m : ℤ[X]) (c : ℤ) :
    Matrix (Fin m.natDegree) (Fin m.natDegree) ℤ[X][X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), (Polynomial.C (P.coeff k)) • (shiftMat m c) ^ k

/-- The companion-matrix norm polynomial `Q_c(T, X) = det(P(T, X · I_d - c · C_m)) ∈ ℤ[T][X]`. -/
private noncomputable def normShiftPoly (P : ℤ[X][X]) (m : ℤ[X]) (c : ℤ) : ℤ[X][X] :=
  (evalMat P m c).det

/-- Diagonal-monic degree invariant for matrices over `ℤ[T][X]`: diagonal entries equal
`X ^ k + (degree < k)` and off-diagonal entries have `degree < k`. -/
private def IsDiagXPow {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) ℤ[X][X]) : Prop :=
  (∀ i : Fin d, (M i i - X ^ k).degree < (k : WithBot ℕ)) ∧
  (∀ i j : Fin d, i ≠ j → (M i j).degree < (k : WithBot ℕ))

private theorem isDiagXPow_entry_le {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℤ[X][X]}
    (hM : IsDiagXPow k M) (i j : Fin d) : (M i j).degree ≤ (k : WithBot ℕ) := by
  by_cases hij : i = j
  · subst hij
    have h1 := hM.1 i
    have hsum : M i i = (M i i - X ^ k) + X ^ k := by ring
    rw [hsum]
    exact (Polynomial.degree_add_le _ _).trans
      (max_le (le_of_lt h1) (by rw [Polynomial.degree_X_pow]))
  · exact le_of_lt (hM.2 i j hij)

private theorem isDiagXPow_shiftMat_pow (m : ℤ[X]) (c : ℤ) (k : ℕ) :
    IsDiagXPow k ((shiftMat m c) ^ k) := by
  induction k with
  | zero =>
    constructor
    · intro i
      simp only [pow_zero, Matrix.one_apply_eq, sub_self, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 0
    · intro i j hij
      simp only [pow_zero, Matrix.one_apply_ne hij, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 0
  | succ k ih =>
    have hconst_deg : ∀ l j : Fin m.natDegree,
        (((compMat m).map (fun z => Polynomial.C (Polynomial.C (c * z)))) l j).degree ≤ 0 := by
      intro l j
      exact Polynomial.degree_C_le
    have hmul_entry : ∀ i j : Fin m.natDegree,
        ((shiftMat m c) ^ (k + 1)) i j =
          ((shiftMat m c) ^ k) i j * X -
          ∑ l : Fin m.natDegree,
            ((shiftMat m c) ^ k) i l * Polynomial.C (Polynomial.C (c * compMat m l j)) := by
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      have hterm : ∀ l : Fin m.natDegree,
          ((shiftMat m c) ^ k) i l * (shiftMat m c) l j =
            ((shiftMat m c) ^ k) i l * Matrix.diagonal (fun _ => (Polynomial.X : ℤ[X][X])) l j -
            ((shiftMat m c) ^ k) i l * Polynomial.C (Polynomial.C (c * compMat m l j)) := by
        intro l
        dsimp only [shiftMat]
        rw [Matrix.sub_apply, Matrix.map_apply, mul_sub]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp [Matrix.diagonal_apply_eq]
      · intro l _ hlj
        rw [Matrix.diagonal_apply_ne (fun _ => (Polynomial.X : ℤ[X][X])) hlj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsum_deg : ∀ i j : Fin m.natDegree,
        (∑ l : Fin m.natDegree,
          ((shiftMat m c) ^ k) i l * Polynomial.C (Polynomial.C (c * compMat m l j))).degree <
          ((k + 1 : ℕ) : WithBot ℕ) := by
      intro i j
      induction Finset.univ (α := Fin m.natDegree) using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      | cons l s hls ihs =>
        rw [Finset.sum_cons]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ihs)
        have h1 : (((shiftMat m c) ^ k) i l).degree ≤ (k : WithBot ℕ) :=
          isDiagXPow_entry_le ih i l
        have h2 : (Polynomial.C (Polynomial.C (c * compMat m l j)) : ℤ[X][X]).degree ≤ (0 : WithBot ℕ) :=
          Polynomial.degree_C_le
        have h3 := (Polynomial.degree_mul_le _ _).trans (add_le_add h1 h2)
        have hlt : ((k : WithBot ℕ) + (0 : WithBot ℕ)) < ((k + 1 : ℕ) : WithBot ℕ) := by
          rw [add_zero]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)
        exact lt_of_le_of_lt h3 hlt
    constructor
    · intro i
      rw [hmul_entry i i]
      have hre : ((shiftMat m c) ^ k) i i * X -
            (∑ l : Fin m.natDegree,
              ((shiftMat m c) ^ k) i l * Polynomial.C (Polynomial.C (c * compMat m l i))) -
            X ^ (k + 1) =
          (((shiftMat m c) ^ k) i i - X ^ k) * X -
            (∑ l : Fin m.natDegree,
              ((shiftMat m c) ^ k) i l * Polynomial.C (Polynomial.C (c * compMat m l i))) := by
        rw [pow_succ]; ring
      rw [hre]
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ (hsum_deg i i))
      have hX1 : (X : ℤ[X][X]).degree = (1 : WithBot ℕ) := Polynomial.degree_X
      have h1 : (((shiftMat m c) ^ k) i i - X ^ k).degree < (k : WithBot ℕ) := ih.1 i
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [hX1]
      cases hd_eq : (((shiftMat m c) ^ k) i i - X ^ k).degree with
      | bot => rw [WithBot.bot_add]; exact WithBot.bot_lt_coe (k + 1)
      | coe r =>
        rw [hd_eq] at h1
        have hrk : r < k := WithBot.coe_lt_coe.mp h1
        have hlt : r + 1 < k + 1 := Nat.add_lt_add_right hrk 1
        calc (r : WithBot ℕ) + (1 : WithBot ℕ)
            = ((r + 1 : ℕ) : WithBot ℕ) := by norm_cast
          _ < ((k + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt
    · intro i j hij
      rw [hmul_entry i j]
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ (hsum_deg i j))
      have h1 : (((shiftMat m c) ^ k) i j).degree < (k : WithBot ℕ) := ih.2 i j hij
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [Polynomial.degree_X]
      cases hd_eq : (((shiftMat m c) ^ k) i j).degree with
      | bot => rw [WithBot.bot_add]; exact WithBot.bot_lt_coe (k + 1)
      | coe r =>
        rw [hd_eq] at h1
        have hrk : r < k := WithBot.coe_lt_coe.mp h1
        have hlt : r + 1 < k + 1 := Nat.add_lt_add_right hrk 1
        calc (r : WithBot ℕ) + (1 : WithBot ℕ)
            = ((r + 1 : ℕ) : WithBot ℕ) := by norm_cast
          _ < ((k + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt

/-- `normShiftPoly P m c` is monic in `X` of degree `P.natDegree * m.natDegree`. -/
private theorem normShiftPoly_monic_and_natDegree (P : ℤ[X][X]) (hP : P.Monic)
    (m : ℤ[X]) (c : ℤ) :
    (normShiftPoly P m c).Monic ∧ (normShiftPoly P m c).natDegree = P.natDegree * m.natDegree := by
  classical
  let n := P.natDegree
  let d := m.natDegree
  -- First show `evalMat P m c` satisfies `IsDiagXPow n`.
  have heval_diag : IsDiagXPow n (evalMat P m c) := by
    have hsplit : evalMat P m c =
        (shiftMat m c) ^ n +
          ∑ k ∈ Finset.range n, (Polynomial.C (P.coeff k)) • (shiftMat m c) ^ k := by
      unfold evalMat
      rw [Finset.sum_range_succ, add_comm, hP.coeff_natDegree, map_one, one_smul]
    have hlow_aux : ∀ t : ℕ, t ≤ n → ∀ i j : Fin d,
        ((∑ k ∈ Finset.range t, (Polynomial.C (P.coeff k)) • (shiftMat m c) ^ k) i j).degree <
          (n : WithBot ℕ) := by
      intro t ht i j
      induction t with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Matrix.zero_apply,
          Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
      | succ t iht =>
        rw [Finset.sum_range_succ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt (iht (by omega)) ?_)
        have h1 : (Polynomial.C (P.coeff t) : ℤ[X][X]).degree ≤ (0 : WithBot ℕ) :=
          Polynomial.degree_C_le
        have h2 : (((shiftMat m c) ^ t) i j).degree ≤ (t : WithBot ℕ) :=
          isDiagXPow_entry_le (isDiagXPow_shiftMat_pow m c t) i j
        have h3 := (Polynomial.degree_mul_le _ _).trans (add_le_add h1 h2)
        rw [zero_add] at h3
        have ht_lt_n : t < n := by omega
        exact lt_of_le_of_lt h3 (WithBot.coe_lt_coe.mpr ht_lt_n)
    have hn_diag := isDiagXPow_shiftMat_pow m c n
    constructor
    · intro i
      rw [hsplit, Matrix.add_apply, add_sub_right_comm]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hn_diag.1 i) (hlow_aux n (le_refl n) i i))
    · intro i j hij
      rw [hsplit, Matrix.add_apply]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hn_diag.2 i j hij) (hlow_aux n (le_refl n) i j))
  -- Diagonal entries are monic of degree `n`.
  have hdiag_monic : ∀ i : Fin d, ((evalMat P m c) i i).Monic := fun i => by
    have h1 : ((evalMat P m c) i i - X ^ n).degree < (n : WithBot ℕ) := heval_diag.1 i
    have hsum : (evalMat P m c) i i = X ^ n + ((evalMat P m c) i i - X ^ n) := by ring
    rw [hsum]
    exact Polynomial.monic_X_pow_add h1
  have hdiag_deg : ∀ i : Fin d, ((evalMat P m c) i i).degree = (n : WithBot ℕ) := fun i => by
    have h1 : ((evalMat P m c) i i - X ^ n).degree < (n : WithBot ℕ) := heval_diag.1 i
    have hsum : (evalMat P m c) i i = X ^ n + ((evalMat P m c) i i - X ^ n) := by ring
    rw [hsum, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow n
    · rw [Polynomial.degree_X_pow]; exact h1
  -- Expand `det` into `σ = 1` (monic of degree `n * d`) plus `σ ≠ 1` (degree `< n * d`).
  have hdet_split : normShiftPoly P m c =
      (∏ i : Fin d, (evalMat P m c) i i) +
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).erase 1,
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, (evalMat P m c) (σ i) i := by
    unfold normShiftPoly
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d)))]
    simp only [map_one, one_smul, Equiv.Perm.one_apply]
    rfl
  have hmain_monic : (∏ i : Fin d, (evalMat P m c) i i).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => hdiag_monic i
  have hmain_deg : (∏ i : Fin d, (evalMat P m c) i i).degree = ((n * d : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_prod_of_monic _ _ fun i _ => hdiag_monic i]
    simp only [hdiag_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm]
    norm_cast
  have hoff_deg : (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).erase 1,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, (evalMat P m c) (σ i) i).degree <
      ((n * d : ℕ) : WithBot ℕ) := by
    have hterm_lt : ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 →
        ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, (evalMat P m c) (σ i) i).degree <
          ((n * d : ℕ) : WithBot ℕ) := by
      intro σ hσ
      have hex_move : ∃ i₀ : Fin d, σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex_move
      have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, (evalMat P m c) (σ i) i).degree ≤
          (∏ i : Fin d, (evalMat P m c) (σ i) i).degree := by
        rw [zsmul_eq_mul]
        exact (Polynomial.degree_mul_le _ _).trans
          (by simpa using add_le_add (Polynomial.degree_C_le (a := ((Equiv.Perm.sign σ : ℤ) : ℤ[X]))) (le_refl _))
      refine lt_of_le_of_lt hsmul ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      have h1 : ((evalMat P m c) (σ i₀) i₀).degree < (n : WithBot ℕ) := heval_diag.2 _ _ hi₀
      have h2 : (∏ i ∈ Finset.univ.erase i₀, (evalMat P m c) (σ i) i).degree ≤
          (((d - 1) * n : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_prod_le _ _).trans ?_
        calc ∑ i ∈ Finset.univ.erase i₀, ((evalMat P m c) (σ i) i).degree
            ≤ ∑ _i ∈ Finset.univ.erase i₀, (n : WithBot ℕ) :=
              Finset.sum_le_sum fun i _ => isDiagXPow_entry_le heval_diag (σ i) i
          _ = (((d - 1) * n : ℕ) : WithBot ℕ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_cast
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i₀))
      cases hd1 : ((evalMat P m c) (σ i₀) i₀).degree with
      | bot => rw [WithBot.bot_add]; exact WithBot.bot_lt_coe (n * d)
      | coe r =>
        rw [hd1] at h1
        have hrn : r < n := WithBot.coe_lt_coe.mp h1
        cases hd2 : (∏ i ∈ Finset.univ.erase i₀, (evalMat P m c) (σ i) i).degree with
        | bot => rw [WithBot.add_bot]; exact WithBot.bot_lt_coe (n * d)
        | coe s =>
          rw [hd2] at h2
          have hs : s ≤ (d - 1) * n := WithBot.coe_le_coe.mp h2
          have hsum_lt : r + s < n * d := by
            have hdn : n + (d - 1) * n = n * d := by
              calc n + (d - 1) * n = (1 + (d - 1)) * n := by ring
                _ = d * n := by rw [Nat.add_sub_cancel' hd_pos]
                _ = n * d := mul_comm d n
            omega
          calc (r : WithBot ℕ) + (s : WithBot ℕ)
              = ((r + s : ℕ) : WithBot ℕ) := by norm_cast
            _ < ((n * d : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hsum_lt
    -- Sum of terms each of degree `< n * d` has degree `< n * d`.
    have hsum_lt_of_forall : ∀ S : Finset (Equiv.Perm (Fin d)),
        (∀ σ ∈ S, σ ≠ 1) →
        (∑ σ ∈ S, (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, (evalMat P m c) (σ i) i).degree <
          ((n * d : ℕ) : WithBot ℕ) := by
      intro S hS
      induction S using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      | cons σ t hσt iht =>
        rw [Finset.sum_cons]
        exact (Polynomial.degree_add_le _ _).trans_lt
          (max_lt (hterm_lt σ (hS σ (Finset.mem_cons_self σ t)))
            (iht fun τ hτ => hS τ (Finset.mem_cons_of_mem hτ)))
    exact hsum_lt_of_forall _ fun σ hσ => (Finset.mem_erase.mp hσ).1
  have hdeg_total : (normShiftPoly P m c).degree = ((n * d : ℕ) : WithBot ℕ) := by
    rw [hdet_split, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hmain_deg
    · rw [hmain_deg]; exact hoff_deg
  refine ⟨?_, Polynomial.natDegree_eq_of_degree_eq_some hdeg_total⟩
  rw [hdet_split]
  exact hmain_monic.add_of_left (hmain_deg.symm ▸ hoff_deg)

/-- **Universal root property of `normShiftPoly`:**
For any field `K`, any ring homomorphism `φ : ℤ[T] →+* K`, and any `a, b ∈ K` with
`P(φ, a) = 0` and `m(b) = 0` (`m` monic of degree `≥ 1`), we have `(normShiftPoly P m c)(φ, a + c*b) = 0`. -/
private theorem eval₂_normShiftPoly_eq_zero {K : Type*} [Field K] (φ : ℤ[X] →+* K)
    (P : ℤ[X][X]) (m : ℤ[X]) (hm : m.Monic) (hd : 1 ≤ m.natDegree) (c : ℤ)
    (a b : K) (ha : P.eval₂ φ a = 0) (hb : m.eval₂ (Int.castRingHom K) b = 0) :
    (normShiftPoly P m c).eval₂ φ (a + (c : K) * b) = 0 := by
  let ev : ℤ[X][X] →+* K := Polynomial.eval₂RingHom φ (a + (c : K) * b)
  let v : Fin m.natDegree → K := fun i => b ^ i.1
  let M : Matrix (Fin m.natDegree) (Fin m.natDegree) K := (evalMat P m c).map ev
  let S : Matrix (Fin m.natDegree) (Fin m.natDegree) K := (shiftMat m c).map ev
  have hSv : S.mulVec v = a • v := by
    have hcomp := compMat_mulVec_pow m hm hd b hb
    ext i
    have hrow : S.mulVec v i = (a + (c : K) * b) * v i -
        (c : K) * (((compMat m).map (Int.castRingHom K)).mulVec v i) := by
      simp only [S, shiftMat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply,
        map_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp [ev, Matrix.diagonal_apply_eq]
        · intro j _ hji
          rw [Matrix.diagonal_apply_ne (fun _ => (Polynomial.X : ℤ[X][X])) hji.symm, map_zero,
            zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      · apply Finset.sum_congr rfl
        intro j _
        have hcz : ev (Polynomial.C (Polynomial.C (c * compMat m i j))) =
            (c : K) * ((compMat m i j : ℤ) : K) := by
          dsimp only [ev]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          have hci : (Polynomial.C (c * compMat m i j) : ℤ[X]) =
              ((c * compMat m i j : ℤ) : ℤ[X]) := (Polynomial.C_eq_intCast _).symm
          rw [hci, map_intCast, Int.cast_mul]
        rw [hcz, eq_intCast, mul_assoc]
    rw [hrow, hcomp, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    ring
  have hSk_v : ∀ k : ℕ, (S ^ k).mulVec v = (a ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have hMv : M.mulVec v = 0 := by
    have hM_sum : M = ∑ k ∈ Finset.range (P.natDegree + 1), (φ (P.coeff k)) • S ^ k := by
      ext i j
      simp only [M, evalMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      · simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · exact congrArg (fun N => N i j) (Matrix.map_pow (shiftMat m c) ev k)
    rw [hM_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
        (∑ j : Fin m.natDegree, φ (P.coeff k) * (S ^ k) i j * v j) =
          φ (P.coeff k) * (a ^ k * v i) := by
      intro k _
      have h1 := congrArg (fun w => w i) (hSk_v k)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
      rw [← h1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl hinner]
    have hfac : (∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) * (a ^ k * v i)) =
        (∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) * a ^ k) * v i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfac, ← Polynomial.eval₂_eq_sum_range, ha, zero_mul]
  -- By Cramer's rule `adjugate * M = det M • 1`, `M.mulVec v = 0` and `v 0 = 1` force `M.det = 0`.
  have hdet0 : M.det = 0 := by
    have h1 : M.det • v = 0 := by
      calc M.det • v = (M.det • (1 : Matrix (Fin m.natDegree) (Fin m.natDegree) K)).mulVec v := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (M.adjugate * M).mulVec v := by rw [Matrix.adjugate_mul]
        _ = M.adjugate.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    have h0 := congrArg (fun w => w ⟨0, hd⟩) h1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, pow_zero, mul_one] at h0
    exact h0
  change ev (normShiftPoly P m c) = 0
  unfold normShiftPoly
  rw [RingHom.map_det]
  exact hdet0

/-! ### 5.4 Linearly Disjoint Specialization of Regular Realizations -/

/-- Any irreducible monic polynomial in `ℚ[X]` remains irreducible in `(RatFunc ℚ)[X]`. -/
private theorem irreducible_map_ratFunc_of_irreducible_rat {f : ℚ[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) : Irreducible (f.map (algebraMap ℚ (RatFunc ℚ))) := by
  have hC_monic : (f.map (Polynomial.C : ℚ →+* ℚ[X])).Monic := hf_monic.map Polynomial.C
  have hmap_eq : f.map (algebraMap ℚ (RatFunc ℚ)) =
      (f.map (Polynomial.C : ℚ →+* ℚ[X])).map (algebraMap ℚ[X] (RatFunc ℚ)) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext fun q => IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) q
  rw [hmap_eq, ← Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hC_monic]
  have hnotUnit : ¬ IsUnit (f.map (Polynomial.C : ℚ →+* ℚ[X])) := by
    intro hu
    have hu' : IsUnit ((f.map (Polynomial.C : ℚ →+* ℚ[X])).map (Polynomial.evalRingHom (0 : ℚ))) :=
      hu.map (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : ℚ)))
    have hback : (f.map (Polynomial.C : ℚ →+* ℚ[X])).map (Polynomial.evalRingHom (0 : ℚ)) = f := by
      rw [Polynomial.map_map]
      have hid : (Polynomial.evalRingHom (0 : ℚ)).comp Polynomial.C = RingHom.id ℚ := by
        ext1; simp
      rw [hid, Polynomial.map_id]
    rw [hback] at hu'
    exact hf_irr.not_isUnit hu'
  rw [irreducible_iff]
  refine ⟨hnotUnit, fun A B hAB => ?_⟩
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hC_monic.leadingCoeff]
  have hA_lc_unit : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
  have hB_lc_unit : IsUnit B.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, mul_comm A.leadingCoeff B.leadingCoeff ▸ hlc⟩
  -- Specialize `T ↦ 0` to get `f = A₀ * B₀` with `deg A₀ = deg A` and `deg B₀ = deg B`.
  let ev0 : ℚ[X] →+* ℚ := Polynomial.evalRingHom (0 : ℚ)
  have hA_deg : (A.map ev0).natDegree = A.natDegree := by
    apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
    exact (hA_lc_unit.map ev0).ne_zero
  have hB_deg : (B.map ev0).natDegree = B.natDegree := by
    apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
    exact (hB_lc_unit.map ev0).ne_zero
  have hspec0 : f = A.map ev0 * B.map ev0 := by
    have hback : (f.map (Polynomial.C : ℚ →+* ℚ[X])).map ev0 = f := by
      rw [Polynomial.map_map]
      have hid : ev0.comp Polynomial.C = RingHom.id ℚ := by ext1; simp [ev0]
      rw [hid, Polynomial.map_id]
    rw [← hback, hAB, Polynomial.map_mul]
  rcases hf_irr.isUnit_or_isUnit hspec0 with hAu | hBu
  · left
    have hA0 : A.natDegree = 0 := by rw [← hA_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hAu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hA0]
    have : A.coeff 0 = A.leadingCoeff := by rw [Polynomial.leadingCoeff, hA0]
    rw [this]
    exact hA_lc_unit.map Polynomial.C
  · right
    have hB0 : B.natDegree = 0 := by rw [← hB_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hBu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hB0]
    have : B.coeff 0 = B.leadingCoeff := by rw [Polynomial.leadingCoeff, hB0]
    rw [this]
    exact hB_lc_unit.map Polynomial.C

/-- Every finite intermediate field `M / ℚ` admits a primitive algebraic integer generator `γ ∈ M`
with a monic integer minimal polynomial `m ∈ ℤ[X]` of degree `Module.finrank ℚ M`. -/
private theorem exists_primitive_int_minpoly {M : Type*} [Field M] [Algebra ℚ M]
    [FiniteDimensional ℚ M] :
    ∃ (γ : M) (m : ℤ[X]),
      ℚ⟮γ⟯ = ⊤ ∧ m.Monic ∧ m.natDegree = Module.finrank ℚ M ∧
      m.map (Int.castRingHom ℚ) = minpoly ℚ γ := by
  obtain ⟨γ₀, hγ₀⟩ := Field.exists_primitive_element ℚ M
  have hγ₀_int : IsIntegral ℚ γ₀ := Algebra.IsIntegral.isIntegral γ₀
  let P₀ := minpoly ℚ γ₀
  let d := P₀.natDegree
  have hP₀_monic : P₀.Monic := minpoly.monic hγ₀_int
  have hd_eq : d = Module.finrank ℚ M := by
    dsimp only [d, P₀]
    rw [← IntermediateField.adjoin.finrank hγ₀_int, hγ₀, IntermediateField.finrank_top']
  obtain ⟨k, q, hk_pos, hkq⟩ := exists_nat_mul_eq_map_intPoly P₀
  -- Scale `γ = k • γ₀`: its minimal polynomial is `X^d + ∑_{i < d} k^{d - 1 - i} q_i X^i ∈ ℤ[X]`.
  let m : ℤ[X] := X ^ d + ∑ i : Fin d, Polynomial.monomial i.1 ((k : ℤ) ^ (d - 1 - i.1) * q.coeff i.1)
  have hm_sum_deg : (∑ i : Fin d, Polynomial.monomial i.1 ((k : ℤ) ^ (d - 1 - i.1) * q.coeff i.1)).degree <
      (d : WithBot ℕ) :=
    degree_sum_monomial_lt _
  have hm_monic : m.Monic := Polynomial.monic_X_pow_add hm_sum_deg
  have hm_deg : m.natDegree = d := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    dsimp only [m]
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow d
    · rw [Polynomial.degree_X_pow]; exact hm_sum_deg
  let kQ : ℚ := (k : ℚ)
  have hkQ_ne : kQ ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  let γ : M := algebraMap ℚ M kQ * γ₀
  have hγ_gen : ℚ⟮γ⟯ = ⊤ := by
    have h1 := IntermediateField.adjoin_simple_mul_algebraMap (F := ℚ) γ₀ kQ hkQ_ne
    rw [mul_comm] at h1
    change ℚ⟮algebraMap ℚ M kQ * γ₀⟯ = ⊤
    rw [h1, hγ₀]
  have hγ_int : IsIntegral ℚ γ := Algebra.IsIntegral.isIntegral γ
  have hγ_root : Polynomial.aeval γ (m.map (Int.castRingHom ℚ)) = 0 := by
    have hcoeff_q : ∀ i : Fin d, ((q.coeff i.1 : ℤ) : ℚ) = kQ * P₀.coeff i.1 := by
      intro i
      have hc := congrArg (fun p : ℚ[X] => p.coeff i.1) hkq
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hc
      exact hc.symm
    have hP₀_eq : P₀ = X ^ d + ∑ i : Fin d, Polynomial.monomial i.1 (P₀.coeff i.1) := by
      ext j
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
      by_cases hj : j < d
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hj)), zero_add]
        rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin d)]
        · rw [Polynomial.coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · intro b _ hb
          rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hb (Fin.ext h)))]
        · intro h; exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin d)) h
      · by_cases hjd : j = d
        · subst hjd
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Finset.sum_eq_zero, add_zero]
          · exact hP₀_monic.coeff_natDegree
          · intro b _; rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt b.2))]
        · have hgt : d < j := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjd), Finset.sum_eq_zero, add_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
          · intro b _; rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt (lt_trans b.2 hgt)))]
    have hcalc : Polynomial.aeval γ (m.map (Int.castRingHom ℚ)) =
        (algebraMap ℚ M kQ) ^ d * Polynomial.aeval γ₀ P₀ := by
      dsimp only [m, γ]
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        map_add, map_pow, Polynomial.aeval_X, map_sum, mul_pow]
      conv_rhs => rw [hP₀_eq]
      rw [map_add, map_pow, Polynomial.aeval_X, map_sum, mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_pow]
      have hc : (Int.castRingHom ℚ) ((k : ℤ) ^ (d - 1 - i.1) * q.coeff i.1) =
          kQ ^ (d - i.1) * P₀.coeff i.1 := by
        rw [map_mul, map_pow]
        change (kQ) ^ (d - 1 - i.1) * ((q.coeff i.1 : ℤ) : ℚ) = _
        rw [hcoeff_q i, ← mul_assoc, ← pow_succ]
        congr 2; omega
      rw [hc, map_mul, map_pow]
      have hpow : (algebraMap ℚ M kQ) ^ (d - i.1) * (algebraMap ℚ M kQ) ^ i.1 =
          (algebraMap ℚ M kQ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.2)]
      calc (algebraMap ℚ M kQ) ^ (d - i.1) * algebraMap ℚ M (P₀.coeff i.1) *
            ((algebraMap ℚ M kQ) ^ i.1 * γ₀ ^ i.1)
          = ((algebraMap ℚ M kQ) ^ (d - i.1) * (algebraMap ℚ M kQ) ^ i.1) *
            (algebraMap ℚ M (P₀.coeff i.1) * γ₀ ^ i.1) := by ring
        _ = (algebraMap ℚ M kQ) ^ d * (algebraMap ℚ M (P₀.coeff i.1) * γ₀ ^ i.1) := by rw [hpow]
    rw [hcalc, minpoly.aeval, mul_zero]
  have hmin_eq : m.map (Int.castRingHom ℚ) = minpoly ℚ γ := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hγ_int) (hm_monic.map (Int.castRingHom ℚ)) (minpoly.dvd ℚ γ hγ_root)
    rw [hm_monic.natDegree_map, hm_deg, ← IntermediateField.adjoin.finrank hγ_int, hγ_gen,
      IntermediateField.finrank_top', hd_eq]
  exact ⟨γ, m, hγ_gen, hm_monic, hm_deg.trans hd_eq, hmin_eq⟩

private theorem aeval_mem_subalgebra {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Subalgebra R A) {x : A} (hx : x ∈ S) (p : R[X]) : Polynomial.aeval x p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hx n)

private theorem mem_adjoin_simple_exists_aeval {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α : E} (hα : IsIntegral F α) {x : E} (hx : x ∈ F⟮α⟯) :
    ∃ q : F[X], Polynomial.aeval α q = x := by
  let pb := IntermediateField.adjoin.powerBasis hα
  let q : F[X] := ∑ i : Fin pb.dim, Polynomial.monomial i.1 (pb.basis.repr ⟨x, hx⟩ i)
  refine ⟨q, ?_⟩
  have hrepr := pb.basis.sum_repr ⟨x, hx⟩
  have hval := congrArg Subtype.val hrepr
  simp only [AddSubmonoidClass.coe_finsetSum] at hval
  rw [← hval]
  dsimp only [q]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.aeval_monomial, pb.basis_eq_pow]
  change algebraMap F E (pb.basis.repr ⟨x, hx⟩ i) * α ^ i.1 =
    (pb.basis.repr ⟨x, hx⟩ i • (pb.gen ^ i.1 : F⟮α⟯) : E)
  rw [Algebra.smul_def]
  rfl

/-- Helper: every finite intermediate field `M / ℚ` inside `AlgebraicClosure ℚ` is contained in
a finite Galois intermediate field `N / ℚ` (the splitting field of a primitive element's minimal
polynomial). -/
private theorem exists_galois_intermediateField_ge (M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ M] :
    ∃ N : IntermediateField ℚ (AlgebraicClosure ℚ),
      M ≤ N ∧ FiniteDimensional ℚ N ∧ IsGalois ℚ N := by
  classical
  obtain ⟨γ, m, hγ_gen, hm_monic, -, hm_min⟩ := exists_primitive_int_minpoly (M := M)
  let mQ : ℚ[X] := m.map (Int.castRingHom ℚ)
  have hmQ_irr : Irreducible mQ := by
    rw [show mQ = minpoly ℚ γ from hm_min]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral γ)
  have hmQ_ne : mQ ≠ 0 := (hm_monic.map (Int.castRingHom ℚ)).ne_zero
  let N : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ (mQ.rootSet (AlgebraicClosure ℚ))
  have hmQ_splits_alg : (mQ.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
    IsAlgClosed.splits _
  have hM_le_N : M ≤ N := by
    have hγ_mem : (γ : AlgebraicClosure ℚ) ∈ mQ.rootSet (AlgebraicClosure ℚ) := by
      rw [Polynomial.mem_rootSet_of_ne hmQ_ne]
      have h1 := minpoly.aeval ℚ γ
      rw [← hm_min] at h1
      have h2 := congrArg (M.val : M →ₐ[ℚ] AlgebraicClosure ℚ) h1
      rw [map_zero, ← Polynomial.aeval_algHom_apply M.val] at h2
      exact h2
    intro x hx
    have hx_ad : (⟨x, hx⟩ : M) ∈ ℚ⟮γ⟯ := hγ_gen ▸ IntermediateField.mem_top
    have hsub : IntermediateField.adjoin ℚ {(γ : AlgebraicClosure ℚ)} ≤ N :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin ℚ _ hγ_mem))
    apply hsub
    have hrange : (ℚ⟮γ⟯.map M.val) = ℚ⟮(γ : AlgebraicClosure ℚ)⟯ := by
      rw [IntermediateField.adjoin_map]
      simp [Set.image_singleton]
    rw [← hrange]
    exact ⟨⟨x, hx⟩, hx_ad, rfl⟩
  haveI : mQ.IsSplittingField ℚ N := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.splits_iff_card_roots]
      have hcard_alg : (mQ.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.card =
          (mQ.map (algebraMap ℚ (AlgebraicClosure ℚ))).natDegree :=
        Polynomial.splits_iff_card_roots.mp hmQ_splits_alg
      have hsub_map : ((mQ.map (algebraMap ℚ N)).roots.map N.val) =
          (mQ.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots := by
        have hall_mem : ∀ r ∈ (mQ.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots, r ∈ N := fun r hr =>
          IntermediateField.subset_adjoin ℚ _
            ((Polynomial.mem_rootSet_of_ne hmQ_ne).mpr (by
              rw [Polynomial.aeval_def, ← Polynomial.eval_map]
              exact (Polynomial.mem_roots (Polynomial.map_ne_zero hmQ_ne)).mp hr))
        have hfac_alg := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_alg
        rw [((hm_monic.map _).map _).leadingCoeff, map_one, one_mul] at hfac_alg
        let rN : Multiset N := (mQ.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.pmap
          (fun a ha => (⟨a, ha⟩ : N)) hall_mem
        have hrN_map : rN.map (N.val : N → AlgebraicClosure ℚ) =
            (mQ.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots := by
          dsimp only [rN]
          rw [Multiset.map_pmap]
          change Multiset.pmap (fun a _ => a) _ _ = _
          rw [Multiset.pmap_eq_map, Multiset.map_id']
        have hfac_N : mQ.map (algebraMap ℚ N) = (rN.map fun a => X - Polynomial.C a).prod := by
          apply Polynomial.map_injective N.val.toRingHom N.val.injective
          rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
          have hcomp : N.val.toRingHom.comp (algebraMap ℚ N) = algebraMap ℚ (AlgebraicClosure ℚ) :=
            RingHom.ext fun q => N.val.commutes q
          rw [hcomp, ← hfac_alg, ← hrN_map, Multiset.map_map]
          congr 1
          apply Multiset.map_congr rfl
          intro a _
          simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rfl
        rw [hfac_N, Polynomial.roots_multiset_prod_X_sub_C]
        exact hrN_map
      rw [← Multiset.card_map N.val, hsub_map, hcard_alg,
        (hm_monic.map _).natDegree_map, (hm_monic.map _).natDegree_map]
    · rw [eq_top_iff]
      intro x _
      have hinv_mem : ∀ z ∈ Algebra.adjoin ℚ (mQ.rootSet N), z⁻¹ ∈ Algebra.adjoin ℚ (mQ.rootSet N) := by
        intro z hz
        by_cases hz0 : z = 0
        · rw [hz0, inv_zero]; exact zero_mem _
        · have hz_int : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
          let q := minpoly ℚ z
          have hq_irr : Irreducible q := minpoly.irreducible hz_int
          have hq0 : Polynomial.aeval z q = 0 := minpoly.aeval ℚ z
          have hc0_ne : q.coeff 0 ≠ 0 := by
            intro h0
            have hXdvd : X ∣ q := Polynomial.X_dvd_iff.mpr h0
            obtain ⟨W, hW⟩ := hXdvd
            rcases hq_irr.isUnit_or_isUnit hW with hXu | hWu
            · exact Polynomial.not_isUnit_X hXu
            · have hWdeg : W.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hWu
              have hW_ne : W ≠ 0 := hWu.ne_zero
              have hq_eq : q = X * Polynomial.C (W.coeff 0) := by
                rw [hW, ← Polynomial.eq_C_of_natDegree_eq_zero hWdeg]
              rw [hq_eq, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
              have hW0_ne : W.coeff 0 ≠ 0 := by
                intro hw0
                exact hW_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hWdeg, hw0, map_zero])
              exact hz0 ((mul_eq_zero.mp hq0).resolve_right
                ((map_ne_zero_iff (algebraMap ℚ N) (algebraMap ℚ N).injective).mpr hW0_ne))
          let r : ℚ[X] := ∑ k ∈ Finset.range q.natDegree, Polynomial.monomial k (q.coeff (k + 1))
          have hqr : q = Polynomial.C (q.coeff 0) + X * r := by
            ext k
            cases k with
            | zero => simp [r]
            | succ k =>
              rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
              dsimp only [r]
              rw [Polynomial.finsetSum_coeff]
              by_cases hk : k < q.natDegree
              · rw [Finset.sum_eq_single k]
                · rw [Polynomial.coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
                · intro b _ hbk
                  rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hbk)]
                · intro h; exact absurd (Finset.mem_range.mpr hk) h
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
                intro b hb
                have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
                rw [Polynomial.coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false hbk)]
          have hzinv : z⁻¹ = algebraMap ℚ N (-(q.coeff 0)⁻¹) * Polynomial.aeval z r := by
            rw [hqr, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hq0
            have h1 : z * Polynomial.aeval z r = -algebraMap ℚ N (q.coeff 0) :=
              eq_neg_of_add_eq_zero_right hq0
            calc z⁻¹ = z⁻¹ * (algebraMap ℚ N (q.coeff 0) * algebraMap ℚ N (q.coeff 0)⁻¹) := by
                  rw [← map_mul, mul_inv_cancel₀ hc0_ne, map_one, mul_one]
              _ = z⁻¹ * (-(z * Polynomial.aeval z r) * algebraMap ℚ N (q.coeff 0)⁻¹) := by
                  rw [h1, neg_neg]
              _ = (z⁻¹ * z) * (-algebraMap ℚ N (q.coeff 0)⁻¹ * Polynomial.aeval z r) := by ring
              _ = algebraMap ℚ N (-(q.coeff 0)⁻¹) * Polynomial.aeval z r := by
                  rw [inv_mul_cancel₀ hz0, one_mul, map_neg]
          rw [hzinv]
          exact mul_mem (Subalgebra.algebraMap_mem _ _) (aeval_mem_subalgebra _ hz r)
      have hfield : (IntermediateField.adjoin ℚ (mQ.rootSet N)).toSubalgebra =
          Algebra.adjoin ℚ (mQ.rootSet N) :=
        IntermediateField.adjoin_eq_algebra_adjoin ℚ (mQ.rootSet N) hinv_mem
      rw [← hfield]
      change x ∈ IntermediateField.adjoin ℚ (mQ.rootSet N)
      have hle_top : N ≤ (IntermediateField.adjoin ℚ (mQ.rootSet N)).map N.val := by
        rw [IntermediateField.adjoin_le_iff]
        intro r hr
        have hrN : r ∈ N := IntermediateField.subset_adjoin ℚ _ hr
        refine ⟨⟨r, hrN⟩, IntermediateField.subset_adjoin ℚ _ ?_, rfl⟩
        rw [Polynomial.mem_rootSet_of_ne hmQ_ne]
        apply Subtype.val_injective
        change N.val (Polynomial.aeval (⟨r, hrN⟩ : N) mQ) = N.val 0
        rw [map_zero, ← Polynomial.aeval_algHom_apply N.val]
        exact (Polynomial.mem_rootSet.mp hr).2
      obtain ⟨y, hy, hyx⟩ := hle_top x.2
      have : y = x := Subtype.ext hyx
      exact this ▸ hy
  exact ⟨N, hM_le_N, Polynomial.IsSplittingField.finiteDimensional N mQ,
    IsGalois.of_separable_splitting_field hmQ_irr.separable⟩

/-- Helper: if `r` is a regular Galois realization over `RatFunc ℚ` and `N / ℚ` is any finite
Galois intermediate field in `AlgebraicClosure ℚ`, then inside `Ω = AlgebraicClosure (RatFunc ℚ)`
the image of `r.L` and the constant-field extension `N(T)` have trivial intersection `⊥`. -/
private theorem inf_eq_bot_of_isRegular {G : Type v} [Group G] [Finite G]
    (r : GaloisRealization (RatFunc ℚ) G) (hreg : r.IsRegular)
    (N : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ N] [IsGalois ℚ N]
    (jL : letI := r.to_field; letI := r.to_algebra; r.L →ₐ[RatFunc ℚ] AlgebraicClosure (RatFunc ℚ))
    (jQ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (RatFunc ℚ)) :
    letI := r.to_field
    letI := r.to_algebra
    ∀ γ : N, jL.fieldRange ⊓ (RatFunc ℚ)⟮jQ (γ : AlgebraicClosure ℚ)⟯ = ⊥ := by
  classical
  letI : Field r.L := r.to_field
  letI : Algebra (RatFunc ℚ) r.L := r.to_algebra
  letI : IsGalois (RatFunc ℚ) r.L := r.to_isGalois
  haveI : FiniteDimensional (RatFunc ℚ) r.L := finiteDimensional_of_realization r.iso
  let Ω := AlgebraicClosure (RatFunc ℚ)
  let EL : IntermediateField (RatFunc ℚ) Ω := jL.fieldRange
  let eL : r.L ≃ₐ[RatFunc ℚ] EL := AlgEquiv.ofInjectiveField jL
  haveI : FiniteDimensional (RatFunc ℚ) EL := eL.toLinearEquiv.finiteDimensional
  haveI : IsGalois (RatFunc ℚ) EL := IsGalois.of_algEquiv eL
  -- Primitive element `γN` of `N / ℚ` with minimal polynomial `fN ∈ ℚ[X]`.
  obtain ⟨γN, hγN⟩ := Field.exists_primitive_element ℚ N
  have hγN_int : IsIntegral ℚ γN := Algebra.IsIntegral.isIntegral γN
  let fN : ℚ[X] := minpoly ℚ γN
  have hfN_monic : fN.Monic := minpoly.monic hγN_int
  have hfN_irr : Irreducible fN := minpoly.irreducible hγN_int
  have hfN_irrF : Irreducible (fN.map (algebraMap ℚ (RatFunc ℚ))) :=
    irreducible_map_ratFunc_of_irreducible_rat hfN_monic hfN_irr
  have hfN_deg : fN.natDegree = Module.finrank ℚ N := by
    rw [← IntermediateField.adjoin.finrank hγN_int, hγN, IntermediateField.finrank_top']
  let EN : IntermediateField (RatFunc ℚ) Ω := (RatFunc ℚ)⟮jQ (γN : AlgebraicClosure ℚ)⟯
  have hQ_tower : (algebraMap (RatFunc ℚ) Ω).comp (algebraMap ℚ (RatFunc ℚ)) = algebraMap ℚ Ω :=
    RingHom.ext fun q => (IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) Ω q).symm
  have hjQ_mem_EN : ∀ z : N, jQ (z : AlgebraicClosure ℚ) ∈ EN := by
    intro z
    obtain ⟨q, hq⟩ := mem_adjoin_simple_exists_aeval hγN_int (hγN ▸ IntermediateField.mem_top : z ∈ ℚ⟮γN⟯)
    have himg : jQ (z : AlgebraicClosure ℚ) =
        Polynomial.aeval (jQ (γN : AlgebraicClosure ℚ)) (q.map (algebraMap ℚ (RatFunc ℚ))) := by
      have h1 := congrArg (jQ.comp N.val) hq
      rw [← Polynomial.aeval_algHom_apply (jQ.comp N.val), AlgHom.comp_apply, AlgHom.comp_apply] at h1
      change jQ (N.val z) = _
      rw [← h1, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hQ_tower]
      rfl
    rw [himg]
    exact aeval_mem_subalgebra EN.toSubalgebra (IntermediateField.mem_adjoin_simple_self _ _) _
  have hfN_zero_EN : Polynomial.aeval (jQ (γN : AlgebraicClosure ℚ))
      (fN.map (algebraMap ℚ (RatFunc ℚ))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hQ_tower]
    have h1 := congrArg (jQ.comp N.val) (minpoly.aeval ℚ γN)
    rw [map_zero, ← Polynomial.aeval_algHom_apply (jQ.comp N.val), AlgHom.comp_apply,
      Polynomial.aeval_def] at h1
    exact h1
  have hγN_intF : IsIntegral (RatFunc ℚ) (jQ (γN : AlgebraicClosure ℚ)) :=
    ⟨fN.map (algebraMap ℚ (RatFunc ℚ)), hfN_monic.map _, hfN_zero_EN⟩
  have hmin_γN_F : minpoly (RatFunc ℚ) (jQ (γN : AlgebraicClosure ℚ)) =
      fN.map (algebraMap ℚ (RatFunc ℚ)) :=
    (minpoly.eq_of_irreducible_of_monic hfN_irrF hfN_zero_EN (hfN_monic.map _)).symm
  haveI : FiniteDimensional (RatFunc ℚ) EN := IntermediateField.adjoin.finiteDimensional hγN_intF
  have hEN_finrank : Module.finrank (RatFunc ℚ) EN = Module.finrank ℚ N := by
    rw [IntermediateField.adjoin.finrank hγN_intF, hmin_γN_F, hfN_monic.natDegree_map, hfN_deg]
  haveI : (fN.map (algebraMap ℚ (RatFunc ℚ))).IsSplittingField (RatFunc ℚ) EN := by
    have hfN_splits_N : (fN.map (algebraMap ℚ N)).Splits :=
      Normal.splits (inferInstance : Normal ℚ N) γN
    obtain ⟨ρ, hρ⟩ := exists_roots_eq_prod (hfN_monic.map (algebraMap ℚ N)) hfN_splits_N
    let jN_EN : N →+* EN :=
      { toFun := fun z => ⟨jQ (z : AlgebraicClosure ℚ), hjQ_mem_EN z⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) }
    have hfac_EN : (fN.map (algebraMap ℚ (RatFunc ℚ))).map (algebraMap (RatFunc ℚ) EN) =
        ∏ i : Fin (fN.map (algebraMap ℚ N)).natDegree, (X - Polynomial.C (jN_EN (ρ i))) := by
      have h1 := congrArg (Polynomial.map jN_EN) hρ
      rw [Polynomial.map_map, Polynomial.map_prod] at h1
      have hcomp : jN_EN.comp (algebraMap ℚ N) =
          (algebraMap (RatFunc ℚ) EN).comp (algebraMap ℚ (RatFunc ℚ)) := by
        refine RingHom.ext fun q => Subtype.ext ?_
        change jQ ((algebraMap ℚ N q : N) : AlgebraicClosure ℚ) =
          algebraMap (RatFunc ℚ) Ω (algebraMap ℚ (RatFunc ℚ) q)
        have hq : ((algebraMap ℚ N q : N) : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) q :=
          N.val.commutes q
        rw [hq, jQ.commutes, IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) Ω]
      rw [Polynomial.map_map, ← hcomp, h1]
      apply Finset.prod_congr rfl
      intro i _
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine ⟨?_, ?_⟩
    · rw [hfac_EN]
      exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
    · rw [eq_top_iff]
      intro x _
      have hgen_mem : (⟨jQ (γN : AlgebraicClosure ℚ),
          IntermediateField.mem_adjoin_simple_self _ _⟩ : EN) ∈
          (fN.map (algebraMap ℚ (RatFunc ℚ))).rootSet EN := by
        rw [Polynomial.mem_rootSet_of_ne (hfN_monic.map _).ne_zero]
        apply Subtype.val_injective
        change EN.val (Polynomial.aeval _ _) = EN.val 0
        rw [map_zero, ← Polynomial.aeval_algHom_apply EN.val]
        exact hfN_zero_EN
      have hsub : Algebra.adjoin (RatFunc ℚ)
          {(⟨jQ (γN : AlgebraicClosure ℚ), IntermediateField.mem_adjoin_simple_self _ _⟩ : EN)} ≤
          Algebra.adjoin (RatFunc ℚ) ((fN.map (algebraMap ℚ (RatFunc ℚ))).rootSet EN) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hgen_mem)
      apply hsub
      obtain ⟨q, hq⟩ := mem_adjoin_simple_exists_aeval hγN_intF x.2
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      refine ⟨q, Subtype.ext ?_⟩
      change EN.val (Polynomial.aeval _ q) = (x : Ω)
      rw [← Polynomial.aeval_algHom_apply EN.val]
      exact hq
  haveI : IsGalois (RatFunc ℚ) EN := IsGalois.of_separable_splitting_field hfN_irrF.separable
  -- Restriction isomorphism `resEquiv : Gal(EN / RatFunc ℚ) ≃* Gal(N / ℚ)`.
  let jN_EN_alg : N →ₐ[ℚ] EN :=
    { toFun := fun z => ⟨jQ (z : AlgebraicClosure ℚ), hjQ_mem_EN z⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by
        change jQ ((algebraMap ℚ N q : N) : AlgebraicClosure ℚ) = algebraMap ℚ Ω q
        have hq : ((algebraMap ℚ N q : N) : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) q :=
          N.val.commutes q
        rw [hq, jQ.commutes]) }
  have hσ_pres : ∀ (σ : Gal(EN/RatFunc ℚ)) (z : N), ∃ w : N, σ (jN_EN_alg z) = jN_EN_alg w := by
    intro σ z
    have hσ_gen : ∃ w₀ : N, σ (jN_EN_alg γN) = jN_EN_alg w₀ := by
      have hfN_splits_N : (fN.map (algebraMap ℚ N)).Splits :=
        Normal.splits (inferInstance : Normal ℚ N) γN
      obtain ⟨ρ, hρ⟩ := exists_roots_eq_prod (hfN_monic.map (algebraMap ℚ N)) hfN_splits_N
      have hroot_σ : Polynomial.aeval (σ (jN_EN_alg γN)) (fN.map (algebraMap ℚ (RatFunc ℚ))) = 0 := by
        rw [Polynomial.aeval_algHom_apply]
        have h0 : Polynomial.aeval (jN_EN_alg γN) (fN.map (algebraMap ℚ (RatFunc ℚ))) = 0 := by
          apply Subtype.val_injective
          change EN.val (Polynomial.aeval _ _) = EN.val 0
          rw [map_zero, ← Polynomial.aeval_algHom_apply EN.val]
          exact hfN_zero_EN
        rw [h0, map_zero]
      have hfac := congrArg (Polynomial.map jN_EN_alg.toRingHom) hρ
      rw [Polynomial.map_map, Polynomial.map_prod] at hfac
      have hcomp : jN_EN_alg.toRingHom.comp (algebraMap ℚ N) =
          (algebraMap (RatFunc ℚ) EN).comp (algebraMap ℚ (RatFunc ℚ)) := by
        refine RingHom.ext fun q => Subtype.ext ?_
        have h1 := congrArg Subtype.val (jN_EN_alg.commutes q)
        change (jN_EN_alg (algebraMap ℚ N q)).1 = algebraMap (RatFunc ℚ) Ω (algebraMap ℚ (RatFunc ℚ) q)
        rw [h1]
        exact (IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) Ω q).symm
      have heval_prod : (∏ i : Fin (fN.map (algebraMap ℚ N)).natDegree,
          (X - Polynomial.C (jN_EN_alg (ρ i)))).eval (σ (jN_EN_alg γN)) = 0 := by
        have h2 : (fN.map (algebraMap ℚ (RatFunc ℚ))).map (algebraMap (RatFunc ℚ) EN) =
            ∏ i : Fin (fN.map (algebraMap ℚ N)).natDegree, (X - Polynomial.C (jN_EN_alg (ρ i))) := by
          rw [Polynomial.map_map, ← hcomp, hfac]
          apply Finset.prod_congr rfl
          intro i _
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rfl
        rw [← h2, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hroot_σ
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval_prod
      obtain ⟨i, -, hi0⟩ := heval_prod
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
      exact ⟨ρ i, hi0⟩
    obtain ⟨w₀, hw₀⟩ := hσ_gen
    obtain ⟨q, hq⟩ := mem_adjoin_simple_exists_aeval hγN_int (hγN ▸ IntermediateField.mem_top : z ∈ ℚ⟮γN⟯)
    refine ⟨Polynomial.aeval w₀ q, ?_⟩
    rw [← hq, ← Polynomial.aeval_algHom_apply jN_EN_alg, ← Polynomial.aeval_algHom_apply jN_EN_alg]
    have hσQ : σ (Polynomial.aeval (jN_EN_alg γN) q) = Polynomial.aeval (σ (jN_EN_alg γN)) q := by
      have hcomp : σ.toRingHom.comp (algebraMap ℚ EN) = algebraMap ℚ EN := by
        refine RingHom.ext fun x => ?_
        have hx_eq : algebraMap ℚ EN x = algebraMap (RatFunc ℚ) EN (algebraMap ℚ (RatFunc ℚ) x) :=
          Subsingleton.elim (algebraMap ℚ EN) ((algebraMap (RatFunc ℚ) EN).comp (algebraMap ℚ (RatFunc ℚ)))
            |> fun h => congrArg (fun f => f x) h
        change σ (algebraMap ℚ EN x) = algebraMap ℚ EN x
        rw [hx_eq]
        exact σ.commutes (algebraMap ℚ (RatFunc ℚ) x)
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      change σ.toRingHom (q.eval₂ (algebraMap ℚ EN) (jN_EN_alg γN)) = _
      rw [Polynomial.hom_eval₂, hcomp]
      rfl
    rw [hσQ, hw₀]
  choose resFun hresFun using hσ_pres
  have hres_hom : ∀ σ : Gal(EN/RatFunc ℚ), ∃ τ : Gal(N/ℚ), ∀ z : N, σ (jN_EN_alg z) = jN_EN_alg (τ z) := by
    intro σ
    let f : N →ₐ[ℚ] N :=
      { toFun := resFun σ
        map_one' := jN_EN_alg.injective (by
          change jN_EN_alg (resFun σ 1) = jN_EN_alg 1
          rw [← hresFun σ 1, map_one, map_one])
        map_mul' := fun x y => jN_EN_alg.injective (by
          change jN_EN_alg (resFun σ (x * y)) = jN_EN_alg (resFun σ x * resFun σ y)
          rw [← hresFun σ (x * y), map_mul, map_mul, hresFun σ x, hresFun σ y, map_mul])
        map_zero' := jN_EN_alg.injective (by
          change jN_EN_alg (resFun σ 0) = jN_EN_alg 0
          rw [← hresFun σ 0, map_zero, map_zero])
        map_add' := fun x y => jN_EN_alg.injective (by
          change jN_EN_alg (resFun σ (x + y)) = jN_EN_alg (resFun σ x + resFun σ y)
          rw [← hresFun σ (x + y), map_add, map_add, hresFun σ x, hresFun σ y, map_add])
        commutes' := fun q => jN_EN_alg.injective (by
          change jN_EN_alg (resFun σ (algebraMap ℚ N q)) = jN_EN_alg (algebraMap ℚ N q)
          rw [← hresFun σ (algebraMap ℚ N q), jN_EN_alg.commutes]
          have hq_eq : algebraMap ℚ EN q = algebraMap (RatFunc ℚ) EN (algebraMap ℚ (RatFunc ℚ) q) :=
            Subsingleton.elim (algebraMap ℚ EN) ((algebraMap (RatFunc ℚ) EN).comp (algebraMap ℚ (RatFunc ℚ)))
              |> fun h => congrArg (fun g => g q) h
          rw [hq_eq]
          exact σ.commutes (algebraMap ℚ (RatFunc ℚ) q)) }
    let τ : Gal(N/ℚ) := AlgEquiv.ofBijective f
      ⟨f.injective, (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.injective⟩
    exact ⟨τ, hresFun σ⟩
  choose resMap hresMap using hres_hom
  let resHom : Gal(EN/RatFunc ℚ) →* Gal(N/ℚ) :=
    { toFun := resMap
      map_one' := AlgEquiv.ext fun z => jN_EN_alg.injective (by
        change jN_EN_alg (resMap 1 z) = jN_EN_alg z
        rw [← hresMap 1 z, AlgEquiv.one_apply])
      map_mul' := fun σ₁ σ₂ => AlgEquiv.ext fun z => jN_EN_alg.injective (by
        change jN_EN_alg (resMap (σ₁ * σ₂) z) = jN_EN_alg (resMap σ₁ (resMap σ₂ z))
        rw [← hresMap (σ₁ * σ₂) z, AlgEquiv.mul_apply, hresMap σ₂ z, hresMap σ₁ (resMap σ₂ z)]) }
  have hres_inj : Function.Injective resHom := by
    intro σ₁ σ₂ h12
    apply AlgEquiv.ext
    intro x
    have hx_eq : σ₁ (jN_EN_alg γN) = σ₂ (jN_EN_alg γN) := by
      rw [hresMap σ₁ γN, hresMap σ₂ γN]
      exact congrArg (fun τ : Gal(N/ℚ) => jN_EN_alg (τ γN)) h12
    let pbEN := IntermediateField.adjoin.powerBasis hγN_intF
    have hhom : σ₁.toAlgHom = σ₂.toAlgHom := pbEN.algHom_ext hx_eq
    exact congrArg (fun f => f x) hhom
  have hres_card : Nat.card Gal(EN/RatFunc ℚ) = Nat.card Gal(N/ℚ) := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, hEN_finrank]
  let resEquiv : Gal(EN/RatFunc ℚ) ≃* Gal(N/ℚ) :=
    MulEquiv.ofBijective resHom
      ((Nat.bijective_iff_injective_and_card resHom).mpr ⟨hres_inj, hres_card⟩)
  -- Regularity of `r` forces `EL ⊓ EN = ⊥`.
  have hEL_inf_EN : EL ⊓ EN = ⊥ := by
    let F' : IntermediateField (RatFunc ℚ) EN := (EL ⊓ EN).restrict inf_le_right
    let H : Subgroup Gal(EN/RatFunc ℚ) := F'.fixingSubgroup
    let HN : Subgroup Gal(N/ℚ) := H.map resEquiv.toMonoidHom
    have hfix_bot : IntermediateField.fixedField HN = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hz_F' : jN_EN_alg z ∈ F' := by
        rw [← IsGalois.fixedField_fixingSubgroup F']
        intro ⟨σ, hσ⟩
        change σ (jN_EN_alg z) = jN_EN_alg z
        rw [hresMap σ z]
        have hmem_HN : resEquiv σ ∈ HN := ⟨σ, hσ, rfl⟩
        have hfix_z : (resEquiv σ) z = z := hz ⟨resEquiv σ, hmem_HN⟩
        exact congrArg jN_EN_alg hfix_z
      have hz_EL : jQ (z : AlgebraicClosure ℚ) ∈ EL :=
        ((IntermediateField.mem_restrict inf_le_right (jN_EN_alg z)).mp hz_F').1
      let xL : r.L := eL.symm ⟨jQ (z : AlgebraicClosure ℚ), hz_EL⟩
      have hxL_img : jL xL = jQ (z : AlgebraicClosure ℚ) := by
        have := eL.apply_symm_apply ⟨jQ (z : AlgebraicClosure ℚ), hz_EL⟩
        exact congrArg Subtype.val this
      have hreg' : ∀ (y : r.L),
          (letI : Algebra ℚ r.L := Algebra.compHom r.L (algebraMap ℚ (RatFunc ℚ));
            IsAlgebraic ℚ y) →
          ∃ c : ℚ, algebraMap (RatFunc ℚ) r.L (algebraMap ℚ (RatFunc ℚ) c) = y := by
        intro y hy
        have hmap : (@algebraMap ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) =
            (@algebraMap ℚ (RatFunc ℚ) _ _ DivisionRing.toRatAlgebra) := Subsingleton.elim _ _
        have hy' : @IsAlgebraic ℚ r.L Rat.instField.toCommRing r.to_field.toDivisionRing.toRing
            (Algebra.compHom r.L (@algebraMap ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ))) y := by
          convert hy using 1
          rw [hmap]
        obtain ⟨c, hc⟩ := hreg y hy'
        refine ⟨c, ?_⟩
        change algebraMap (RatFunc ℚ) r.L
          ((@algebraMap ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)) c) = y at hc
        rwa [hmap] at hc
      have hxL_alg : letI : Algebra ℚ r.L := Algebra.compHom r.L (algebraMap ℚ (RatFunc ℚ));
          IsAlgebraic ℚ xL := by
        letI : Algebra ℚ r.L := Algebra.compHom r.L (algebraMap ℚ (RatFunc ℚ))
        obtain ⟨q, hq_ne, hq0⟩ := (Algebra.IsIntegral.isIntegral (R := ℚ) z).isAlgebraic
        refine ⟨q, hq_ne, ?_⟩
        apply jL.injective
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : jL.toRingHom.comp (algebraMap ℚ r.L) = algebraMap ℚ Ω := by
          refine RingHom.ext fun a => ?_
          change jL (algebraMap (RatFunc ℚ) r.L (algebraMap ℚ (RatFunc ℚ) a)) = algebraMap ℚ Ω a
          rw [jL.commutes, IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) Ω]
        rw [hcomp]
        change q.eval₂ (algebraMap ℚ Ω) (jL xL) = 0
        rw [hxL_img]
        have h1 := congrArg (jQ.comp N.val) hq0
        rw [map_zero, ← Polynomial.aeval_algHom_apply (jQ.comp N.val), AlgHom.comp_apply,
          Polynomial.aeval_def] at h1
        exact h1
      obtain ⟨c, hc⟩ := hreg' xL hxL_alg
      have hzc : z = algebraMap ℚ N c := by
        apply (jQ.comp N.val).injective
        change jQ (z : AlgebraicClosure ℚ) = jQ (N.val (algebraMap ℚ N c))
        rw [← hxL_img, ← hc, N.val.commutes, jQ.commutes, jL.commutes,
          IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) Ω]
      rw [hzc]
      exact IntermediateField.algebraMap_mem _ c
    have hHN_top : HN = ⊤ := by
      have hcard_HN : Nat.card HN = Nat.card Gal(N/ℚ) := by
        rw [← IntermediateField.finrank_fixedField_eq_card HN, hfix_bot,
          IntermediateField.finrank_bot', IsGalois.card_aut_eq_finrank]
      rw [eq_top_iff]
      have hsub_eq : (HN : Set Gal(N/ℚ)) = Set.univ :=
        Set.Finite.eq_of_subset_of_card_le (Set.toFinite Set.univ) (Set.subset_univ _)
          (by
            rw [Nat.card_congr (Equiv.Set.univ Gal(N/ℚ))]
            exact le_of_eq hcard_HN.symm)
      intro τ _
      have : τ ∈ (HN : Set Gal(N/ℚ)) := hsub_eq ▸ Set.mem_univ τ
      exact this
    have hH_top : H = ⊤ := by
      ext σ
      simp only [Subgroup.mem_top, iff_true]
      have hmem : resEquiv σ ∈ HN := hHN_top ▸ Subgroup.mem_top _
      obtain ⟨σ', hσ', heq⟩ := hmem
      exact resEquiv.injective heq ▸ hσ'
    have hF'_bot : F' = ⊥ := by
      rw [← IsGalois.fixedField_fixingSubgroup F']
      change IntermediateField.fixedField H = ⊥
      rw [hH_top]
      exact IsGalois.fixedField_top
    rw [eq_bot_iff]
    intro x hx
    have hxF' : (⟨x, hx.2⟩ : EN) ∈ F' :=
      (IntermediateField.mem_restrict inf_le_right ⟨x, hx.2⟩).mpr hx
    rw [hF'_bot] at hxF'
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hxF'
    exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
  intro γ
  have hle : (RatFunc ℚ)⟮jQ (γ : AlgebraicClosure ℚ)⟯ ≤ EN :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (hjQ_mem_EN γ))
  exact le_bot_iff.mp ((inf_le_inf_left EL hle).trans (le_of_eq hEL_inf_EN))

/-- **Linearly Disjoint Specialization Theorem (Milestone 3 core):**
Given a finite group `G` that is regularly realizable over `ℚ(T)` (`IsRegularRealizable ℚ G`) and
ANY finite intermediate field `M` inside `AlgebraicClosure ℚ`, there exists a finite Galois
intermediate field `E` inside `AlgebraicClosure ℚ` with `Gal(E/ℚ) ≃* G` that is linearly
disjoint from `M` (`E ⊓ M = ⊥`). -/
theorem exists_linearlyDisjoint_specialization {G : Type v} [Group G] [Finite G]
    (hG : IsRegularRealizable ℚ G) (M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ M] :
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ Nonempty (G ≃* Gal(E/ℚ)) ∧ E ⊓ M = ⊥ := by
  classical
  obtain ⟨r, hreg⟩ := hG.exists_regular_realization
  letI : Field r.L := r.to_field
  letI : Algebra (RatFunc ℚ) r.L := r.to_algebra
  letI : IsGalois (RatFunc ℚ) r.L := r.to_isGalois
  haveI : FiniteDimensional (RatFunc ℚ) r.L := finiteDimensional_of_realization r.iso
  -- Step 1: Specialization model `(θ, P, E_ex)` for `r`.
  obtain ⟨θ, P, E_ex, hθ_gen, hminP, hP_monic, hP_deg, hP_irr, hE_ne, hspec⟩ :=
    exists_specialization_model_adjoinRoot r
  have hn_pos : 1 ≤ P.natDegree := by rw [hP_deg]; exact Nat.card_pos (α := G)
  -- Step 2: Primitive algebraic integer generator `γ` of `M / ℚ` with integer minpoly `m ∈ ℤ[X]`,
  -- and finite Galois overfield `N ≥ M`.
  obtain ⟨γ, m, -, hm_monic, hm_deg, hm_min⟩ := exists_primitive_int_minpoly (M := M)
  have hd_pos : 1 ≤ m.natDegree := by rw [hm_deg]; exact Module.finrank_pos
  let mQ : ℚ[X] := m.map (Int.castRingHom ℚ)
  have hmQ_irr : Irreducible mQ := by
    rw [show mQ = minpoly ℚ γ from hm_min]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral γ)
  obtain ⟨N, hM_le_N, hN_fin, hN_gal⟩ := exists_galois_intermediateField_ge M
  -- Step 3: Embed `r.L` and `AlgebraicClosure ℚ` into `Ω = AlgebraicClosure (RatFunc ℚ)`.
  let Ω := AlgebraicClosure (RatFunc ℚ)
  let jL : r.L →ₐ[RatFunc ℚ] Ω := IsAlgClosed.lift
  let jQ : AlgebraicClosure ℚ →ₐ[ℚ] Ω := IsAlgClosed.lift
  let EL : IntermediateField (RatFunc ℚ) Ω := jL.fieldRange
  let eL : r.L ≃ₐ[RatFunc ℚ] EL := AlgEquiv.ofInjectiveField jL
  haveI : FiniteDimensional (RatFunc ℚ) EL := eL.toLinearEquiv.finiteDimensional
  haveI : IsGalois (RatFunc ℚ) EL := IsGalois.of_algEquiv eL
  let EM : IntermediateField (RatFunc ℚ) Ω := (RatFunc ℚ)⟮jQ (γ : AlgebraicClosure ℚ)⟯
  have hEL_inf_EM : EL ⊓ EM = ⊥ :=
    inf_eq_bot_of_isRegular r hreg N jL jQ ⟨(γ : AlgebraicClosure ℚ), hM_le_N γ.2⟩
  have hQ_tower : (algebraMap (RatFunc ℚ) Ω).comp (algebraMap ℚ (RatFunc ℚ)) = algebraMap ℚ Ω :=
    RingHom.ext fun q => (IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) Ω q).symm
  have hm_zero_EM : Polynomial.aeval (jQ (γ : AlgebraicClosure ℚ))
      (mQ.map (algebraMap ℚ (RatFunc ℚ))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hQ_tower]
    have h1 := minpoly.aeval ℚ γ
    rw [← hm_min] at h1
    have h2 := congrArg (jQ.comp M.val) h1
    rw [map_zero, ← Polynomial.aeval_algHom_apply (jQ.comp M.val), AlgHom.comp_apply,
      Polynomial.aeval_def] at h2
    exact h2
  have hγ_intF : IsIntegral (RatFunc ℚ) (jQ (γ : AlgebraicClosure ℚ)) :=
    ⟨mQ.map (algebraMap ℚ (RatFunc ℚ)), (hm_monic.map _).map _, hm_zero_EM⟩
  have hmin_γ_F : minpoly (RatFunc ℚ) (jQ (γ : AlgebraicClosure ℚ)) =
      mQ.map (algebraMap ℚ (RatFunc ℚ)) :=
    (minpoly.eq_of_irreducible_of_monic
      (irreducible_map_ratFunc_of_irreducible_rat (hm_monic.map _) hmQ_irr)
      hm_zero_EM ((hm_monic.map _).map _)).symm
  haveI : FiniteDimensional (RatFunc ℚ) EM := IntermediateField.adjoin.finiteDimensional hγ_intF
  have hEM_finrank : Module.finrank (RatFunc ℚ) EM = m.natDegree := by
    rw [IntermediateField.adjoin.finrank hγ_intF, hmin_γ_F, (hm_monic.map _).natDegree_map,
      hm_monic.natDegree_map]
  have hEL_finrank : Module.finrank (RatFunc ℚ) EL = P.natDegree := by
    rw [hP_deg, ← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr (r.iso.trans (AlgEquiv.autCongr eL)).toEquiv).symm
  have hsup_finrank : Module.finrank (RatFunc ℚ) ↥(EL ⊔ EM) = P.natDegree * m.natDegree := by
    have hld : EL.LinearDisjoint EM := IntermediateField.LinearDisjoint.of_inf_eq_bot hEL_inf_EM
    rw [hld.finrank_sup, hEL_finrank, hEM_finrank]
  -- Step 4: Pigeonhole over `c : ℤ` yields `c₁ : ℤ` with `(RatFunc ℚ)⟮jL θ + c₁ * jQ γ⟯ = EL ⊔ EM`.
  haveI : FiniteDimensional (RatFunc ℚ) ↥(EL ⊔ EM) := IntermediateField.finiteDimensional_sup EL EM
  haveI : Finite (IntermediateField (RatFunc ℚ) ↥(EL ⊔ EM)) :=
    Field.finite_intermediateField_of_exists_primitive_element (F := RatFunc ℚ) (E := ↥(EL ⊔ EM))
      (Field.exists_primitive_element (RatFunc ℚ) ↥(EL ⊔ EM))
  let θ_sup : ↥(EL ⊔ EM) := ⟨jL θ, IsConcreteLE.le_iff.mp (le_sup_left : EL ≤ EL ⊔ EM) ⟨θ, rfl⟩⟩
  let γ_sup : ↥(EL ⊔ EM) := ⟨jQ (γ : AlgebraicClosure ℚ),
    IsConcreteLE.le_iff.mp (le_sup_right : EM ≤ EL ⊔ EM) (IntermediateField.mem_adjoin_simple_self _ _)⟩
  let subOf : ℤ → IntermediateField (RatFunc ℚ) ↥(EL ⊔ EM) :=
    fun c => (RatFunc ℚ)⟮θ_sup + (c : ↥(EL ⊔ EM)) * γ_sup⟯
  obtain ⟨c₁, c₂, hc_ne, hsub_eq⟩ := Finite.exists_ne_map_eq_of_infinite subOf
  have hsub_top : subOf c₁ = ⊤ := by
    rw [eq_top_iff]
    have h1_mem : θ_sup + (c₁ : ↥(EL ⊔ EM)) * γ_sup ∈ subOf c₁ :=
      IntermediateField.mem_adjoin_simple_self _ _
    have h2_mem : θ_sup + (c₂ : ↥(EL ⊔ EM)) * γ_sup ∈ subOf c₁ := by
      rw [hsub_eq]; exact IntermediateField.mem_adjoin_simple_self _ _
    have hdiff_mem : ((c₁ - c₂ : ℤ) : ↥(EL ⊔ EM)) * γ_sup ∈ subOf c₁ := by
      have hsub := (subOf c₁).sub_mem h1_mem h2_mem
      have hre : (θ_sup + (c₁ : ↥(EL ⊔ EM)) * γ_sup) - (θ_sup + (c₂ : ↥(EL ⊔ EM)) * γ_sup) =
          ((c₁ - c₂ : ℤ) : ↥(EL ⊔ EM)) * γ_sup := by push_cast; ring
      rwa [hre] at hsub
    have hcd_ne : ((c₁ - c₂ : ℤ) : RatFunc ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (sub_ne_zero.mpr hc_ne)
    have hγ_mem : γ_sup ∈ subOf c₁ := by
      have hsmul : (((c₁ - c₂ : ℤ) : RatFunc ℚ)⁻¹) • (((c₁ - c₂ : ℤ) : ↥(EL ⊔ EM)) * γ_sup) ∈
          subOf c₁ := SMulMemClass.smul_mem (((c₁ - c₂ : ℤ) : RatFunc ℚ)⁻¹) hdiff_mem
      have hval : (((c₁ - c₂ : ℤ) : RatFunc ℚ)⁻¹) • (((c₁ - c₂ : ℤ) : ↥(EL ⊔ EM)) * γ_sup) =
          γ_sup := by
        rw [Algebra.smul_def, ← mul_assoc]
        have hcast : ((c₁ - c₂ : ℤ) : ↥(EL ⊔ EM)) =
            algebraMap (RatFunc ℚ) ↥(EL ⊔ EM) ((c₁ - c₂ : ℤ) : RatFunc ℚ) := by simp
        rw [hcast, ← map_mul, inv_mul_cancel₀ hcd_ne, map_one, one_mul]
      rwa [hval] at hsmul
    have hθ_mem : θ_sup ∈ subOf c₁ := by
      have hmul : ((c₁ : ℤ) : RatFunc ℚ) • γ_sup ∈ subOf c₁ :=
        SMulMemClass.smul_mem ((c₁ : ℤ) : RatFunc ℚ) hγ_mem
      have hsub := (subOf c₁).sub_mem h1_mem hmul
      have hval : (θ_sup + (c₁ : ↥(EL ⊔ EM)) * γ_sup) - ((c₁ : ℤ) : RatFunc ℚ) • γ_sup = θ_sup := by
        rw [Algebra.smul_def]
        have hcast : algebraMap (RatFunc ℚ) ↥(EL ⊔ EM) ((c₁ : ℤ) : RatFunc ℚ) = (c₁ : ↥(EL ⊔ EM)) := by
          simp
        rw [hcast]; ring
      rwa [hval] at hsub
    have hEL_le : EL ≤ (subOf c₁).map (EL ⊔ EM).val := by
      rintro x ⟨y, rfl⟩
      obtain ⟨q, rfl⟩ := mem_adjoin_simple_exists_aeval (Algebra.IsIntegral.isIntegral θ)
        (hθ_gen ▸ IntermediateField.mem_top : y ∈ (RatFunc ℚ)⟮θ⟯)
      refine ⟨Polynomial.aeval θ_sup q, aeval_mem_subalgebra (subOf c₁).toSubalgebra hθ_mem q, ?_⟩
      change (EL ⊔ EM).val (Polynomial.aeval θ_sup q) = jL (Polynomial.aeval θ q)
      rw [← Polynomial.aeval_algHom_apply (EL ⊔ EM).val, ← Polynomial.aeval_algHom_apply jL]
      rfl
    have hEM_le : EM ≤ (subOf c₁).map (EL ⊔ EM).val :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨γ_sup, hγ_mem, rfl⟩)
    intro x _
    have hx_mem : (x : Ω) ∈ (subOf c₁).map (EL ⊔ EM).val := (sup_le hEL_le hEM_le) x.2
    obtain ⟨y, hy, hyx⟩ := hx_mem
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  -- Step 5: `Q := normShiftPoly P m c₁ ∈ ℤ[T][X]` is monic of degree `n * d` and irreducible over `ℚ(T)`.
  let Q : ℤ[X][X] := normShiftPoly P m c₁
  obtain ⟨hQ_monic, hQ_deg⟩ := normShiftPoly_monic_and_natDegree P hP_monic m c₁
  have hQ_deg_pos : 1 ≤ Q.natDegree := by rw [hQ_deg]; exact Nat.mul_pos hn_pos hd_pos
  let w : ↥(EL ⊔ EM) := θ_sup + (c₁ : ↥(EL ⊔ EM)) * γ_sup
  have hw_int : IsIntegral (RatFunc ℚ) w := Algebra.IsIntegral.isIntegral w
  have hw_root_Q : Polynomial.aeval w (toRatFuncPoly Q) = 0 := by
    apply Subtype.val_injective
    change (EL ⊔ EM).val (Polynomial.aeval w (toRatFuncPoly Q)) = (EL ⊔ EM).val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply (EL ⊔ EM).val, Polynomial.aeval_def, toRatFuncPoly,
      Polynomial.eval₂_map]
    let φΩ : ℤ[X] →+* Ω := (algebraMap (RatFunc ℚ) Ω).comp intPolyToRatFunc
    have hP_zero_Ω : P.eval₂ φΩ (jL θ) = 0 := by
      have h1 : P.eval₂ φΩ (jL θ) = jL (Polynomial.aeval θ (toRatFuncPoly P)) := by
        rw [Polynomial.aeval_def, toRatFuncPoly, Polynomial.eval₂_map]
        symm
        change jL.toRingHom (P.eval₂ ((algebraMap (RatFunc ℚ) r.L).comp intPolyToRatFunc) θ) = _
        rw [Polynomial.hom_eval₂]
        congr 1
        refine RingHom.ext fun p => ?_
        exact jL.commutes (intPolyToRatFunc p)
      rw [h1, hminP, minpoly.aeval, map_zero]
    have hm_zero_Ω : m.eval₂ (Int.castRingHom Ω) (jQ (γ : AlgebraicClosure ℚ)) = 0 := by
      have h1 := hm_zero_EM
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map] at h1
      convert h1 using 2
      exact RingHom.ext fun z => by simp
    exact eval₂_normShiftPoly_eq_zero φΩ P m hm_monic hd_pos c₁ (jL θ) (jQ (γ : AlgebraicClosure ℚ))
      hP_zero_Ω hm_zero_Ω
  have hQ_min : toRatFuncPoly Q = minpoly (RatFunc ℚ) w := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hw_int) (toRatFuncPoly_monic hQ_monic) (minpoly.dvd (RatFunc ℚ) w hw_root_Q)
    rw [toRatFuncPoly_natDegree hQ_monic, hQ_deg, ← IntermediateField.adjoin.finrank hw_int]
    change P.natDegree * m.natDegree ≤ Module.finrank (RatFunc ℚ) (subOf c₁)
    rw [hsub_top, IntermediateField.finrank_top', hsup_finrank]
  have hQ_irr : Irreducible (toRatFuncPoly Q) := by
    rw [hQ_min]; exact minpoly.irreducible hw_int
  -- Step 6: Apply 1-variable HIT over `ℚ` to `{P, Q}` with exclusion `E_ex`.
  obtain ⟨t₀, -, ht₀_E, ht₀_irr⟩ :=
    exists_hilbert_specialization_gt {P, Q}
      (fun f hf => by
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · exact ⟨hP_monic, hn_pos, hP_irr⟩
        · rw [Finset.mem_singleton.mp hf']; exact ⟨hQ_monic, hQ_deg_pos, hQ_irr⟩)
      E_ex hE_ne 0
  have hP₀_irr : Irreducible (specializeRat P (t₀ : ℤ)) := ht₀_irr P (Finset.mem_insert_self P {Q})
  have hQ₀_irr : Irreducible (specializeRat Q (t₀ : ℤ)) :=
    ht₀_irr Q (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q))
  -- Step 7: Specialize `AdjoinRoot (P(t₀, X))` into `AlgebraicClosure ℚ` and prove `E ⊓ M = ⊥`.
  haveI : Fact (Irreducible (specializeRat P (t₀ : ℤ))) := ⟨hP₀_irr⟩
  obtain ⟨hGal_K, ⟨iso_K⟩⟩ := hspec (t₀ : ℤ) ht₀_E hP₀_irr
  let K₀ := AdjoinRoot (specializeRat P (t₀ : ℤ))
  haveI : IsGalois ℚ K₀ := hGal_K
  haveI : FiniteDimensional ℚ K₀ := finiteDimensional_of_realization iso_K
  let ιK : K₀ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := ιK.fieldRange
  let eK : K₀ ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField ιK
  haveI : FiniteDimensional ℚ E := eK.toLinearEquiv.finiteDimensional
  haveI : IsGalois ℚ E := IsGalois.of_algEquiv eK
  have hE_finrank : Module.finrank ℚ E = P.natDegree := by
    rw [hP_deg, ← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr (iso_K.trans (AlgEquiv.autCongr eK)).toEquiv).symm
  let α : AlgebraicClosure ℚ := ιK (AdjoinRoot.root (specializeRat P (t₀ : ℤ)))
  have hα_mem : α ∈ E := ⟨AdjoinRoot.root (specializeRat P (t₀ : ℤ)), rfl⟩
  let w₀ : ↥(E ⊔ M) :=
    ⟨α, IsConcreteLE.le_iff.mp (le_sup_left : E ≤ E ⊔ M) hα_mem⟩ +
    (c₁ : ↥(E ⊔ M)) * ⟨γ.1, IsConcreteLE.le_iff.mp (le_sup_right : M ≤ E ⊔ M) γ.2⟩
  have hw₀_root : Polynomial.aeval w₀ (specializeRat Q (t₀ : ℤ)) = 0 := by
    apply Subtype.val_injective
    change (E ⊔ M).val (Polynomial.aeval w₀ (specializeRat Q (t₀ : ℤ))) = (E ⊔ M).val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply (E ⊔ M).val, Polynomial.aeval_def, specializeRat,
      Polynomial.eval₂_map]
    let φQ : ℤ[X] →+* AlgebraicClosure ℚ :=
      (algebraMap ℚ (AlgebraicClosure ℚ)).comp (evalIntToRat (t₀ : ℤ))
    have hP₀_zero : P.eval₂ φQ α = 0 := by
      have h1 : P.eval₂ φQ α = (specializeRat P (t₀ : ℤ)).eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) α := by
        rw [specializeRat, Polynomial.eval₂_map]
      rw [h1, ← Polynomial.aeval_def]
      change Polynomial.aeval (ιK (AdjoinRoot.root (specializeRat P (t₀ : ℤ)))) (specializeRat P (t₀ : ℤ)) = 0
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
      have hEq : (algebraMap ℚ K₀) = AdjoinRoot.of (specializeRat P (t₀ : ℤ)) := Subsingleton.elim _ _
      rw [hEq, AdjoinRoot.eval₂_root, map_zero]
    have hm₀_zero : m.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) (γ : AlgebraicClosure ℚ) = 0 := by
      have h1 := minpoly.aeval ℚ γ
      rw [← hm_min] at h1
      have h2 := congrArg (M.val : M →ₐ[ℚ] AlgebraicClosure ℚ) h1
      rw [map_zero, ← Polynomial.aeval_algHom_apply M.val, Polynomial.aeval_def, Polynomial.eval₂_map] at h2
      have hcomp : Int.castRingHom (AlgebraicClosure ℚ) =
          (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) :=
        RingHom.ext fun z => by simp
      rw [hcomp]
      exact h2
    exact eval₂_normShiftPoly_eq_zero φQ P m hm_monic hd_pos c₁ α (γ : AlgebraicClosure ℚ)
      hP₀_zero hm₀_zero
  have hw₀_int : IsIntegral ℚ w₀ := Algebra.IsIntegral.isIntegral w₀
  have hmin_w₀ : minpoly ℚ w₀ = specializeRat Q (t₀ : ℤ) :=
    (minpoly.eq_of_irreducible_of_monic hQ₀_irr hw₀_root (specializeRat_monic hQ_monic (t₀ : ℤ))).symm
  haveI : FiniteDimensional ℚ ↥(E ⊔ M) := IntermediateField.finiteDimensional_sup E M
  have hfin_ge : P.natDegree * m.natDegree ≤ Module.finrank ℚ ↥(E ⊔ M) := by
    have h1 : Module.finrank ℚ (ℚ⟮w₀⟯) = P.natDegree * m.natDegree := by
      rw [IntermediateField.adjoin.finrank hw₀_int, hmin_w₀, specializeRat_natDegree hQ_monic (t₀ : ℤ),
        hQ_deg]
    rw [← h1]
    exact Submodule.finrank_le (ℚ⟮w₀⟯).toSubmodule
  have hfin_le : Module.finrank ℚ ↥(E ⊔ M) ≤ P.natDegree * m.natDegree := by
    rw [← hE_finrank, hm_deg]
    exact IntermediateField.finrank_sup_le E M
  have hfin_eq : Module.finrank ℚ ↥(E ⊔ M) = Module.finrank ℚ E * Module.finrank ℚ M := by
    rw [hE_finrank, ← hm_deg]; omega
  have hld_EM : E.LinearDisjoint M := IntermediateField.LinearDisjoint.of_finrank_sup hfin_eq
  exact ⟨E, inferInstance, inferInstance, ⟨iso_K.trans (AlgEquiv.autCongr eK)⟩, hld_EM.inf_eq_bot⟩

/-! ### 5.5 Direct Products with a Regular Factor and Arbitrary Finite Direct Powers -/

/-- If a finite group `G` is **regularly** realizable over `ℚ(T)` and a finite group `H` is
realizable over `ℚ` (with NO coprimality or abelianness assumption), then `G × H` is realizable
over `ℚ`. -/
theorem isRealizable_prod_of_regular {G : Type u} {H : Type v}
    [Group G] [Finite G] [Group H] [Finite H]
    (hG : IsRegularRealizable ℚ G) (hH : IsRealizable ℚ H) :
    IsRealizable ℚ (G × H) := by
  obtain ⟨rH⟩ := hH.exists_realization
  letI : Field rH.L := rH.to_field
  letI : Algebra ℚ rH.L := rH.to_algebra
  letI : IsGalois ℚ rH.L := rH.to_isGalois
  haveI : FiniteDimensional ℚ rH.L := finiteDimensional_of_realization rH.iso
  let ιH : rH.L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := ιH.fieldRange
  let eH : rH.L ≃ₐ[ℚ] M := AlgEquiv.ofInjectiveField ιH
  haveI : FiniteDimensional ℚ M := eH.toLinearEquiv.finiteDimensional
  haveI : IsGalois ℚ M := IsGalois.of_algEquiv eH
  obtain ⟨E, hE_fin, hE_gal, ⟨isoE⟩, hinf⟩ := exists_linearlyDisjoint_specialization hG M
  exact ⟨⟨GaloisRealization.supOfInfEqBot E M hinf isoE
    (rH.iso.trans (AlgEquiv.autCongr eH))⟩⟩

/-- Symmetric form: if `H` is regularly realizable over `ℚ(T)` and `G` is realizable over `ℚ`,
then `G × H` is realizable over `ℚ`. -/
theorem isRealizable_prod_of_regular_right {G : Type u} {H : Type v}
    [Group G] [Finite G] [Group H] [Finite H]
    (hG : IsRealizable ℚ G) (hH : IsRegularRealizable ℚ H) :
    IsRealizable ℚ (G × H) :=
  isRealizable_of_mulEquiv (MulEquiv.prodComm (M := H) (N := G))
    (isRealizable_prod_of_regular hH hG)

/-- Any finite indexed direct product of finite groups each regularly realizable over `ℚ(T)` is
realizable over `ℚ`. -/
private theorem isRealizable_fin_pi_of_regular :
    ∀ (k : ℕ) (G : Fin k → Type v) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, IsRegularRealizable ℚ (G i)) → IsRealizable ℚ (∀ i, G i)
  | 0, G, _, _, _ => by
      haveI : Subsingleton (∀ i : Fin 0, G i) := inferInstance
      exact isRealizable_trivial
  | k + 1, G, _, _, hG => by
      let G' : Fin k → Type v := fun i => G i.castSucc
      have hIH : IsRealizable ℚ (∀ i : Fin k, G' i) :=
        isRealizable_fin_pi_of_regular k G' fun i => hG i.castSucc
      have hprod : IsRealizable ℚ (G (Fin.last k) × (∀ i : Fin k, G' i)) :=
        isRealizable_prod_of_regular (hG (Fin.last k)) hIH
      let e : (G (Fin.last k) × (∀ i : Fin k, G' i)) ≃* (∀ i : Fin (k + 1), G i) :=
        { toFun := fun p i => Fin.lastCases p.1 (fun j => p.2 j) i
          invFun := fun f => (f (Fin.last k), fun j => f j.castSucc)
          left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp)
          right_inv := fun f => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          map_mul' := fun p q => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
      exact isRealizable_of_mulEquiv e hprod

/-- Any finite indexed direct product of finite groups each regularly realizable over `ℚ(T)` is
realizable as a Galois group over `ℚ`. -/
theorem isRealizable_pi_of_regular {ι : Type w} [Finite ι] {G : ι → Type v}
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsRegularRealizable ℚ (G i)) :
    IsRealizable ℚ (∀ i, G i) := by
  haveI := Fintype.ofFinite ι
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin := isRealizable_fin_pi_of_regular (Fintype.card ι)
    (fun j => G (σ.symm j)) (fun j => hG (σ.symm j))
  let e : (∀ j : Fin (Fintype.card ι), G (σ.symm j)) ≃* (∀ i : ι, G i) :=
    ({ Equiv.piCongrLeft' G σ with map_mul' := fun _ _ => rfl } :
      (∀ i : ι, G i) ≃* (∀ j : Fin (Fintype.card ι), G (σ.symm j))).symm
  exact isRealizable_of_mulEquiv e hfin

/-- Every finite direct power `Fin n → G` of a finite group `G` regularly realizable over `ℚ(T)` is
realizable as a Galois group over `ℚ`. -/
theorem isRealizable_pow_of_regular {G : Type v} [Group G] [Finite G]
    (hG : IsRegularRealizable ℚ G) (n : ℕ) : IsRealizable ℚ (Fin n → G) :=
  isRealizable_pi_of_regular (fun _ : Fin n => hG)

/-! ### 5.6 Concrete nontrivial witness: `ℤˣ ≅ C₂` is regularly realizable over `ℚ(T)` -/

/-- **Nontrivial witness of regularity:** the cyclic group `ℤˣ` of order `2` is regularly
realizable over `ℚ(T)` via the quadratic extension `ℚ(T)[X] / (X² - T)`. -/
theorem isRegularRealizable_units_int : IsRegularRealizable ℚ ℤˣ := by
  let p : (RatFunc ℚ)[X] := X ^ 2 - Polynomial.C RatFunc.X
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C RatFunc.X (by norm_num)
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  -- `p = X^2 - T` is irreducible over `RatFunc ℚ` (parity of `RatFunc.intDegree`).
  have hp_no_root : ∀ u : RatFunc ℚ, u ^ 2 ≠ RatFunc.X := by
    intro u hu
    have hu_ne : u ≠ 0 := fun h0 => RatFunc.X_ne_zero (by rw [← hu, h0]; norm_num)
    have hdeg := congrArg RatFunc.intDegree hu
    rw [pow_two, RatFunc.intDegree_mul hu_ne hu_ne, RatFunc.intDegree_X] at hdeg
    omega
  have hp_irr : Irreducible p := by
    have hnotU : ¬ IsUnit p := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    rw [irreducible_iff]
    refine ⟨hnotU, fun A B hAB => ?_⟩
    have hA_ne : A ≠ 0 := fun h0 => hp_monic.ne_zero (by rw [hAB, h0, zero_mul])
    have hB_ne : B ≠ 0 := fun h0 => hp_monic.ne_zero (by rw [hAB, h0, mul_zero])
    have hsum : A.natDegree + B.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hp_deg]
    by_cases hA0 : A.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hA_ne, hA0]; rfl)
    · by_cases hB0 : B.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hB_ne, hB0]; rfl)
      · exfalso
        have hA1 : A.natDegree = 1 := by omega
        let r : RatFunc ℚ := -A.coeff 0 * A.leadingCoeff⁻¹
        have hA_root : A.eval r = 0 := by
          have hA_eq := Polynomial.eq_X_add_C_of_degree_le_one
            (Polynomial.degree_le_of_natDegree_le (le_of_eq hA1))
          have hlc : A.coeff 1 = A.leadingCoeff := by rw [Polynomial.leadingCoeff, hA1]
          conv_lhs => rhs; rw [hA_eq]
          rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_C, hlc]
          dsimp only [r]
          have hlc_ne : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA_ne
          field_simp [hlc_ne]
          ring
        have hp_root : p.eval r = 0 := by rw [hAB, Polynomial.eval_mul, hA_root, zero_mul]
        dsimp only [p] at hp_root
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hp_root
        exact hp_no_root r (sub_eq_zero.mp hp_root)
  haveI : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  let α : L := AdjoinRoot.root p
  let pb : PowerBasis (RatFunc ℚ) L := AdjoinRoot.powerBasis hp_monic.ne_zero
  haveI : FiniteDimensional (RatFunc ℚ) L := pb.finite
  have hα_sq : α ^ 2 = algebraMap (RatFunc ℚ) L RatFunc.X := by
    have h0 : p.eval₂ (AdjoinRoot.of p) α = 0 := AdjoinRoot.eval₂_root p
    dsimp only [p] at h0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hα_sq
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc ℚ) L).injective (by rw [← hα_sq, map_zero]))
  have hneg_ne : -α ≠ α := fun h => by
    have h2 : (2 : L) * α = 0 := by linear_combination -h
    have h2_ne : (2 : L) ≠ 0 := by
      intro h0
      have h2F : (2 : RatFunc ℚ) = 0 :=
        (algebraMap (RatFunc ℚ) L).injective (by rw [map_ofNat, map_zero]; exact h0)
      norm_num at h2F
    exact hα_ne ((mul_eq_zero.mp h2).resolve_left h2_ne)
  -- `p` splits in `L` as `(X - α)(X + α)`, so `L` is a splitting field and Galois over `RatFunc ℚ`.
  have hp_fac : p.map (algebraMap (RatFunc ℚ) L) = (X - Polynomial.C α) * (X - Polynomial.C (-α)) := by
    dsimp only [p]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hα_sq,
      map_pow]
    simp only [map_neg, sub_neg_eq_add]
    ring
  haveI : p.IsSplittingField (RatFunc ℚ) L := by
    refine ⟨?_, ?_⟩
    · rw [hp_fac]
      exact (Polynomial.Splits.X_sub_C α).mul (Polynomial.Splits.X_sub_C (-α))
    · rw [eq_top_iff]
      intro x _
      have hα_mem : α ∈ p.rootSet L :=
        (Polynomial.mem_rootSet_of_ne hp_monic.ne_zero).mpr (by
          rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root p)
      have hsub : Algebra.adjoin (RatFunc ℚ) {α} ≤ Algebra.adjoin (RatFunc ℚ) (p.rootSet L) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_mem)
      apply hsub
      induction x using AdjoinRoot.induction_on with
      | ih q =>
        change AdjoinRoot.mk p q ∈ Algebra.adjoin (RatFunc ℚ) {α}
        rw [← AdjoinRoot.aeval_eq]
        exact Polynomial.aeval_mem_adjoin_singleton (RatFunc ℚ) α
  haveI : IsGalois (RatFunc ℚ) L := IsGalois.of_separable_splitting_field hp_irr.separable
  -- Automorphism `σ : Gal(L / RatFunc ℚ)` sending `α ↦ -α`.
  have hneg_root : p.eval₂ (AdjoinRoot.of p) (-α) = 0 := by
    dsimp only [p]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, neg_sq, hα_sq]
    change AdjoinRoot.of p RatFunc.X - AdjoinRoot.of p RatFunc.X = 0
    rw [sub_self]
  let σHom : L →ₐ[RatFunc ℚ] L := AdjoinRoot.liftAlgHom p (Algebra.ofId (RatFunc ℚ) L) (-α) hneg_root
  have hσ_α : σHom α = -α := AdjoinRoot.lift_root hneg_root
  let σ : Gal(L/RatFunc ℚ) := AlgEquiv.ofBijective σHom
    ⟨σHom.injective, (LinearMap.injective_iff_surjective (f := σHom.toLinearMap)).mp σHom.injective⟩
  have hσ_sq : σ * σ = 1 := by
    apply AlgEquiv.ext
    intro x
    have hhom : (σ * σ).toAlgHom = AlgHom.id (RatFunc ℚ) L := by
      apply pb.algHom_ext
      change σHom (σHom α) = α
      rw [hσ_α, map_neg, hσ_α, neg_neg]
    exact congrArg (fun f => f x) hhom
  have hσ_ne : σ ≠ 1 := fun h1 => hneg_ne (by
    have h := congrArg (fun f : Gal(L/RatFunc ℚ) => f α) h1
    change σHom α = α at h
    rwa [hσ_α] at h)
  -- Group isomorphism `ℤˣ ≃* Gal(L / RatFunc ℚ)` sending `1 ↦ 1` and `-1 ↦ σ`.
  let φ : ℤˣ →* Gal(L/RatFunc ℚ) :=
    { toFun := fun u => if u = 1 then 1 else σ
      map_one' := by simp
      map_mul' := fun u v => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp [hσ_sq] }
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, hne1] at huv
      exact absurd huv.symm hσ_ne
    · simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, hne1] at huv
      exact absurd huv hσ_ne
    · rfl
  have hcard : Nat.card ℤˣ = Nat.card Gal(L/RatFunc ℚ) := by
    rw [IsGalois.card_aut_eq_finrank, pb.finrank, AdjoinRoot.powerBasis_dim, hp_deg,
      Nat.card_eq_fintype_card]
    decide
  let iso : ℤˣ ≃* Gal(L/RatFunc ℚ) :=
    MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)
  let r : GaloisRealization (RatFunc ℚ) ℤˣ :=
    { L := L
      to_field := inferInstance
      to_algebra := inferInstance
      to_isGalois := inferInstance
      iso := iso }
  refine ⟨⟨r, ?_⟩⟩
  -- Prove regularity: every `x ∈ L` algebraic over `ℚ` lies in `Set.range (algebraMap ℚ L)`.
  letI : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  letI : Algebra ℚ L := Algebra.compHom L (algebraMap ℚ (RatFunc ℚ))
  intro x hx
  have hpb_dim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hp_deg]
  let a : RatFunc ℚ := pb.basis.repr x ⟨0, by omega⟩
  let b : RatFunc ℚ := pb.basis.repr x ⟨1, by omega⟩
  have hx_eq : x = algebraMap (RatFunc ℚ) L a + algebraMap (RatFunc ℚ) L b * α := by
    have hsum := pb.basis.sum_repr x
    rw [← hsum]
    have h2 : ∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i =
        pb.basis.repr x ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
        pb.basis.repr x ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
      calc ∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i
          = ∑ j : Fin 2, pb.basis.repr x (j.cast hpb_dim.symm) • pb.basis (j.cast hpb_dim.symm) := by
            refine Finset.sum_equiv (finCongr hpb_dim) (fun _ => by simp) ?_
            intro i _
            congr 2
        _ = pb.basis.repr x ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
            pb.basis.repr x ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := Fin.sum_univ_two _
    rw [h2, pb.basis_eq_pow, pb.basis_eq_pow, Algebra.smul_def, Algebra.smul_def]
    simp [a, b, pb, α]
  have hσ_x : σ x = algebraMap (RatFunc ℚ) L a - algebraMap (RatFunc ℚ) L b * α := by
    rw [hx_eq, map_add, map_mul, σ.commutes, σ.commutes]
    change algebraMap (RatFunc ℚ) L a + algebraMap (RatFunc ℚ) L b * σHom α = _
    rw [hσ_α]
    ring
  have hσ_alg : IsAlgebraic ℚ (σ x) := by
    obtain ⟨q, hq_ne, hq0⟩ := hx
    refine ⟨q, hq_ne, ?_⟩
    have h1 := congrArg σ hq0
    rw [map_zero] at h1
    rw [Polynomial.aeval_def] at h1 ⊢
    change σ.toRingHom (q.eval₂ (algebraMap ℚ L) x) = 0 at h1
    rw [Polynomial.hom_eval₂] at h1
    have hcomp : σ.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ L :=
      RingHom.ext fun q0 => σ.commutes (algebraMap ℚ (RatFunc ℚ) q0)
    rw [hcomp] at h1
    exact h1
  have hdiff_alg : IsAlgebraic ℚ (x - σ x) :=
    (hx.isIntegral.sub hσ_alg.isIntegral).isAlgebraic
  have hsq_alg : IsAlgebraic ℚ ((x - σ x) ^ 2) :=
    (hdiff_alg.isIntegral.pow 2).isAlgebraic
  have hsq_eq : (x - σ x) ^ 2 = algebraMap (RatFunc ℚ) L (4 * b ^ 2 * RatFunc.X) := by
    rw [hσ_x, hx_eq]
    have hdiff : (algebraMap (RatFunc ℚ) L a + algebraMap (RatFunc ℚ) L b * α) -
        (algebraMap (RatFunc ℚ) L a - algebraMap (RatFunc ℚ) L b * α) =
        2 * algebraMap (RatFunc ℚ) L b * α := by ring
    rw [hdiff, mul_pow, mul_pow, hα_sq, map_mul, map_mul, map_pow]
    have h4 : (2 : L) ^ 2 = algebraMap (RatFunc ℚ) L 4 := by
      have h4' : (4 : RatFunc ℚ) = 2 ^ 2 := by norm_num
      rw [h4', map_pow, map_ofNat]
    rw [h4]
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hrat_alg : IsAlgebraic ℚ (4 * b ^ 2 * RatFunc.X) := by
      rw [hsq_eq] at hsq_alg
      obtain ⟨q, hq_ne, hq0⟩ := hsq_alg
      refine ⟨q, hq_ne, ?_⟩
      apply (algebraMap (RatFunc ℚ) L).injective
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact hq0
    have hC : ∃ c : ℚ, 4 * b ^ 2 * RatFunc.X = RatFunc.C c := by
      by_contra hnotC
      exact RatFunc.transcendental_of_ne_C (f := 4 * b ^ 2 * RatFunc.X) hnotC hrat_alg
    obtain ⟨c, hc⟩ := hC
    have h4_ne : (4 : RatFunc ℚ) ≠ 0 := by norm_num
    have h4b_ne : 4 * b ^ 2 ≠ 0 := mul_ne_zero h4_ne (pow_ne_zero 2 hb_ne)
    have hdeg := congrArg RatFunc.intDegree hc
    rw [RatFunc.intDegree_mul h4b_ne RatFunc.X_ne_zero,
      RatFunc.intDegree_mul h4_ne (pow_ne_zero 2 hb_ne),
      pow_two, RatFunc.intDegree_mul hb_ne hb_ne, RatFunc.intDegree_X, RatFunc.intDegree_C] at hdeg
    have h4deg : RatFunc.intDegree (4 : RatFunc ℚ) = 0 := by
      rw [show (4 : RatFunc ℚ) = RatFunc.C 4 from by simp, RatFunc.intDegree_C]
    omega
  rw [hb0, map_zero, zero_mul, add_zero] at hx_eq
  rw [hx_eq] at hx ⊢
  have ha_alg : IsAlgebraic ℚ a := by
    obtain ⟨q, hq_ne, hq0⟩ := hx
    refine ⟨q, hq_ne, ?_⟩
    apply (algebraMap (RatFunc ℚ) L).injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
    exact hq0
  have ha_C : ∃ c : ℚ, a = RatFunc.C c := by
    by_contra hnotC
    exact RatFunc.transcendental_of_ne_C (f := a) hnotC ha_alg
  obtain ⟨c, hc⟩ := ha_C
  refine ⟨c, ?_⟩
  change algebraMap (RatFunc ℚ) L (RatFunc.C c) = algebraMap (RatFunc ℚ) L a
  rw [hc]

end InverseGalois
