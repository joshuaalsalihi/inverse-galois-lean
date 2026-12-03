module

public import InverseGalois.GaloisCertVerifier
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.ReduceModChar

/-!
# End-to-end realizations from polynomial certificates

This module turns explicit polynomial certificate data into end-to-end
`InverseGalois.IsRealizable` results, on top of the certificate bridges of
`InverseGalois.GaloisCertVerifier`.  The first case is the classical `A₅` certificate
`X ^ 5 + 20 * X + 16`: its square discriminant puts the Galois group inside `A₅`, its
reductions mod `3, 7, 23` exhibit elements of orders `5, 3, 2`, and the only subgroup of
`A₅` of order divisible by `30` is `A₅` itself.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

@[expose] public section

namespace InverseGalois

open Polynomial

noncomputable section

/-! ## Section 4: An end-to-end realization: `IsRealizable ℚ (alternatingGroup (Fin 5))`

The classical certificate `f = X ^ 5 + 20 * X + 16` for `A₅` (discriminant `32000 ^ 2`,
factorization patterns `[5]`, `[1, 1, 3]`, `[1, 2, 2]` at `3`, `7`, `23`) is turned into a
kernel-checked realization, combining the discriminant criterion, the mod-`p` certificates and
the Frobenius cycle-type bridge of the sections above.  All certificate data are checked by the
kernel in this file.

The pattern is deliberately reusable: for a monic integer polynomial `f` one supplies

* a square root of `discr f` (here via an integral resultant chain on the recorded data);
* for each auxiliary prime `p`, the reduction `f mod p`, a Bezout certificate for its
  separability, and an explicit factorization into monic irreducibles;
* the resulting Frobenius cycle types, which give elements of the orders dividing `|Gal|`.

For `f = X ^ 5 + 20X + 16` this pins `Gal` to be `A₅` and realizes it over `ℚ`. -/

open scoped Polynomial

/-- A ring-hom-free rewriting of `Polynomial.C` on natural casts, in the direction needed to
make `ring` see coefficients (needed because the tactics do not evaluate `ZMod` numerals). -/
private lemma C_natCast_eq {R : Type*} [Semiring R] (n : ℕ) : (C (n : R) : R[X]) = n :=
  Polynomial.C_eq_natCast n

private lemma C_natCast_mul {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) :
    (C (n : R) * p : R[X]) = n * p := by
  rw [Polynomial.C_eq_natCast]

/-- A linear polynomial `X + C c` is irreducible over any domain. -/
private lemma irreducible_X_add_C' {R : Type*} [CommRing R] [IsDomain R] (c : R) :
    Irreducible (X + C c : R[X]) := by
  rw [show X + C c = X - C (-c) by rw [map_neg, sub_neg_eq_add]]
  exact Polynomial.irreducible_X_sub_C _

/-! ### The polynomial and its discriminant -/

/-- The certificate polynomial `X ^ 5 + 20 * X + 16` over `ℤ`. -/
private abbrev a5f : ℤ[X] := X^5 + C 20 * X + C 16

/-- Its image in `ℚ[X]`, to which the discriminant criterion applies. -/
private abbrev a5fQ : ℚ[X] := a5f.map (Int.castRingHom ℚ)

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private lemma a5f_monic : a5f.Monic := by
  unfold a5f
  monicity!

/-- The explicit rational model of `a5fQ`. -/
private def a5Q : ℚ[X] := X^5 + C 20 * X + C 16

private lemma a5fQ_eq : a5fQ = a5Q := by
  simp only [a5fQ, a5f, a5Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  norm_num

/-- `C n` as a plain numeral of `ℚ[X]`, in the direction needed to make `ring` see coefficients. -/
private lemma C1c : (C (1 : ℚ) : ℚ[X]) = 1 := rfl
private lemma C4c : (C (4 : ℚ) : ℚ[X]) = 4 := rfl
private lemma C5c : (C (5 : ℚ) : ℚ[X]) = 5 := rfl
private lemma C16c : (C (16 : ℚ) : ℚ[X]) = 16 := rfl
private lemma C20c : (C (20 : ℚ) : ℚ[X]) = 20 := rfl

private lemma a5Q_monic : a5Q.Monic := by
  unfold a5Q
  monicity!

private lemma a5Q_natDegree : a5Q.natDegree = 5 := by
  unfold a5Q
  compute_degree!

private lemma a5Q_deriv : a5Q.derivative = C 5 * (X^4 + C 4) := by
  unfold a5Q
  simp only [derivative_add, derivative_mul, derivative_X, derivative_C, derivative_pow,
    zero_mul, mul_one, zero_add, add_zero]
  rw [mul_add, show (C (5 : ℚ) * C 4 : ℚ[X]) = C 20 by rw [← map_mul]; norm_num]
  norm_num

/-- `discr f = Res(f, f')` for the monic quintic (the sign is trivial in degree `5`). -/
private lemma a5Q_h1 : a5Q.discr = a5Q.resultant (C 5 * (X^4 + C 4)) 5 4 := by
  have hdeg : 0 < a5Q.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, a5Q_natDegree]
    norm_num
  have h := resultant_deriv (f := a5Q) hdeg
  rw [a5Q_deriv, a5Q_monic.leadingCoeff, a5Q_natDegree] at h
  norm_num at h
  exact h.symm

/-- Peel the scalar `5 = f'.leadingCoeff` off the resultant. -/
private lemma a5Q_h2 : a5Q.resultant (C 5 * (X^4 + C 4)) 5 4 =
    5^5 * a5Q.resultant (X^4 + C 4) 5 4 :=
  resultant_C_mul_right (f := a5Q) (g := (X^4 + C 4 : ℚ[X])) (m := 5) (n := 4) 5

/-- First Euclidean reduction: `f = (C 16 * (X + 1)) + (X^4 + 4) * X`. -/
private lemma a5Q_h3 : a5Q.resultant (X^4 + C 4 : ℚ[X]) 5 4 =
    (C 16 * (X + C (1 : ℚ)) : ℚ[X]).resultant (X^4 + C 4) 5 4 := by
  have hcond1 : (X : ℚ[X]).natDegree + 4 ≤ 5 := by
    rw [Polynomial.natDegree_X]
  have hcond2 : (X^4 + C 4 : ℚ[X]).natDegree ≤ 4 := by compute_degree
  have h := resultant_add_mul_left (f := (C 16 * (X + C (1 : ℚ)) : ℚ[X]))
    (g := (X^4 + C 4 : ℚ[X])) (p := (X : ℚ[X])) 5 4 hcond1 hcond2
  rw [show (C 16 * (X + C (1 : ℚ)) : ℚ[X]) + (X^4 + C 4) * X = a5Q by
    unfold a5Q; simp only [C1c, C4c, C16c, C20c]; ring] at h
  exact h

/-- Peel the scalar `16` off the resultant. -/
private lemma a5Q_h4 : (C 16 * (X + C (1 : ℚ)) : ℚ[X]).resultant (X^4 + C 4 : ℚ[X]) 5 4 =
    16^4 * (X + C (1 : ℚ) : ℚ[X]).resultant (X^4 + C 4) 5 4 :=
  resultant_C_mul_left (f := (X + C (1 : ℚ) : ℚ[X])) (g := (X^4 + C 4 : ℚ[X]))
    (m := 5) (n := 4) 16

/-- Second Euclidean reduction: `X^4 + 4 = 5 + (X + 1) * (X^3 - X^2 + X - 1)`, and a linear
resultant is evaluation, giving `5`. -/
private lemma a5Q_h5 : (X + C (1 : ℚ) : ℚ[X]).resultant (X^4 + C 4) 5 4 = 5 := by
  have hcond : (X + C (1 : ℚ) : ℚ[X]).natDegree ≤ 1 := by compute_degree
  have h := resultant_add_left_deg (f := (X + C (1 : ℚ) : ℚ[X])) (g := (X^4 + C 4 : ℚ[X]))
    (m := 1) (k := 4) (n := 4) hcond
  have h5a : (X + C (1 : ℚ) : ℚ[X]).resultant (X^4 + C 4) 1 4 = 5 := by norm_num
  rw [h5a] at h
  rw [show ((X^4 + C 4 : ℚ[X]).coeff 4) = 1 by simp] at h
  norm_num at h
  exact h

/-- The discriminant is `5^5 * 16^4 * 5 = 32000 ^ 2`. -/
private lemma a5Q_discr : a5Q.discr = 32000^2 := by
  calc a5Q.discr
      = a5Q.resultant (C 5 * (X^4 + C 4)) 5 4 := a5Q_h1
    _ = 5^5 * a5Q.resultant (X^4 + C 4) 5 4 := a5Q_h2
    _ = 5^5 * (C 16 * (X + C (1 : ℚ)) : ℚ[X]).resultant (X^4 + C 4) 5 4 := by rw [a5Q_h3]
    _ = 5^5 * (16^4 * (X + C (1 : ℚ) : ℚ[X]).resultant (X^4 + C 4) 5 4) := by rw [a5Q_h4]
    _ = 5^5 * (16^4 * 5) := by rw [a5Q_h5]
    _ = 32000^2 := by norm_num

private lemma a5fQ_monic : a5fQ.Monic := by
  rw [a5fQ_eq]
  exact a5Q_monic

private lemma a5fQ_natDegree : a5fQ.natDegree = 5 := by
  rw [a5fQ_eq]
  exact a5Q_natDegree

private lemma a5fQ_discr : a5fQ.discr = 32000^2 := by
  rw [a5fQ_eq]
  exact a5Q_discr

private lemma a5fQ_discr_sq : IsSquare a5fQ.discr :=
  ⟨32000, by rw [a5fQ_discr]; norm_num⟩

/-! ### Irreducible factors of small degree must exist for a reducible quintic -/

/-- A monic degree-`5` polynomial that is not irreducible has a monic irreducible factor of
degree at most `2`: a nontrivial factorization has two factors of degrees summing to `5` (one of
them at most `2`), and that factor has an irreducible factor of no larger degree. -/
private lemma exists_irreducible_factor_le_two {K : Type*} [Field K] {f : K[X]} (hmon : f.Monic)
    (hdeg : f.natDegree = 5) (hf : ¬ Irreducible f) :
    ∃ p : K[X], Irreducible p ∧ p ∣ f ∧ p.natDegree ≤ 2 := by
  have hf0 : f ≠ 0 := hmon.ne_zero
  have hnu : ¬ IsUnit f := by
    intro h
    have h1 : f.degree = 0 := degree_eq_zero_of_isUnit h
    rw [Polynomial.degree_eq_natDegree hf0, hdeg] at h1
    exact absurd h1 (by decide)
  have hred : ∃ g h : K[X], f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra hcon
    apply hf
    refine ⟨hnu, fun a b hab => ?_⟩
    by_contra h
    push_neg at h
    exact hcon ⟨a, b, hab, h.1, h.2⟩
  obtain ⟨g, h, hfgh, hgu, hhu⟩ := hred
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at hfgh
    exact hf0 hfgh
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hfgh
    exact hf0 hfgh
  have hdegsum : g.natDegree + h.natDegree = 5 := by
    rw [← hdeg, hfgh, Polynomial.natDegree_mul hg0 hh0]
  by_cases hg2 : g.natDegree ≤ 2
  · obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    refine ⟨p, hpirr, hpdvd.trans ?_,
      (Polynomial.natDegree_le_of_dvd hpdvd hg0).trans hg2⟩
    rw [hfgh]; exact dvd_mul_right g h
  · have hg2' : 2 < g.natDegree := Nat.lt_of_not_le hg2
    have hh2 : h.natDegree ≤ 2 := by omega
    obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hhu hh0
    refine ⟨p, hpirr, hpdvd.trans ?_,
      (Polynomial.natDegree_le_of_dvd hpdvd hh0).trans hh2⟩
    rw [hfgh]; exact dvd_mul_left h g

/-! ### The reduction mod `3` is irreducible

The recorded certificate is `u * f + v * (X ^ 9 - X) = 1` over `ℤ/3ℤ`.  Since `X ^ 9 - X` is the
product of all monic irreducibles over `ℤ/3ℤ` of degree dividing `2`, an irreducible factor of
`f mod 3` of degree `1` or `2` would divide `X ^ 9 - X`, hence `1`; so `f mod 3` has no
irreducible factor of degree at most `2` and, having degree `5`, is irreducible. -/

private def a5f3 : (ZMod 3)[X] := X^5 + 2 * X + 1

private lemma a5f_mod3 : a5f.map (Int.castRingHom (ZMod 3)) = a5f3 := by
  simp only [a5f, a5f3, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rfl

private def u3 : (ZMod 3)[X] := 2*X^8 + X^7 + 2*X^6 + X^5 + X^4 + 2*X^3 + X^2 + 2*X + 1

private def v3 : (ZMod 3)[X] := X^4 + 2*X^3 + X^2 + 2*X + 1

/-- The recorded mod-`3` Bezout certificate `u3 * f + v3 * (X ^ 9 - X) = 1`. -/
private lemma a5f3_bezout : u3 * a5f3 + v3 * (X^9 - X) = 1 := by
  simp only [u3, v3, a5f3]
  ring_nf
  reduce_mod_char

private lemma a5f3_monic : a5f3.Monic := by
  rw [show a5f3 = (X^5 + 2*X + 1 : (ZMod 3)[X]) from rfl]
  monicity!

private lemma a5f3_natDegree : a5f3.natDegree = 5 := by
  rw [show a5f3 = (X^5 + 2*X + 1 : (ZMod 3)[X]) from rfl]
  compute_degree!

private lemma a5f3_irreducible : Irreducible a5f3 := by
  by_contra hf
  obtain ⟨p, hpirr, hpdvd, hp2⟩ := exists_irreducible_factor_le_two a5f3_monic a5f3_natDegree hf
  have hp1 : 0 < p.natDegree := by
    rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
    · exfalso
      refine hpirr.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr ?_)
      rw [Polynomial.degree_eq_natDegree hpirr.ne_zero, h0]
      rfl
    · exact hpos
  have hp_dvd2 : p.natDegree ∣ 2 := by
    have h : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
    rcases h with h | h <;> rw [h] <;> norm_num
  have hp_dvd_h9 : p ∣ X^9 - X := by
    have h := (hpirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 2)).mp hp_dvd2
    rwa [show Nat.card (ZMod 3) = 3 by rw [Nat.card_eq_fintype_card, ZMod.card],
      show (3 : ℕ)^2 = 9 by norm_num] at h
  have hcop : IsCoprime a5f3 (X^9 - X : (ZMod 3)[X]) := ⟨u3, v3, a5f3_bezout⟩
  obtain ⟨a, b, hab⟩ := hcop
  have hunit : IsUnit p := by
    apply isUnit_of_dvd_one
    rw [← hab]
    have h1 : p ∣ a * a5f3 := by
      obtain ⟨c, hc⟩ := hpdvd
      exact ⟨a * c, by rw [hc]; ring⟩
    have h2 : p ∣ b * (X^9 - X) := by
      obtain ⟨c, hc⟩ := hp_dvd_h9
      exact ⟨b * c, by rw [hc]; ring⟩
    exact dvd_add h1 h2
  exact hpirr.1 hunit

private lemma a5f3_irreducible_mod : Irreducible (a5f.map (Int.castRingHom (ZMod 3))) := by
  rw [a5f_mod3]
  exact a5f3_irreducible

/-- `f` is irreducible over `ℚ`, by irreducibility of its reduction mod `3`. -/
private lemma a5f_irred : Irreducible a5fQ :=
  irreducible_map_rat_of_irreducible_map_zmod a5f_monic a5f3_irreducible_mod

private lemma a5fQ_sep : a5fQ.Separable := a5f_irred.separable

/-! ### The reduction mod `7`: separability certificate and factorization `1 + 1 + 3` -/

private def a5f7 : (ZMod 7)[X] := X^5 + 6 * X + 2

private lemma a5f_mod7 : a5f.map (Int.castRingHom (ZMod 7)) = a5f7 := by
  simp only [a5f, a5f7, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rfl

private def u7 : (ZMod 7)[X] := 2*X^3 + 5*X^2 + 2*X + 5

private def v7 : (ZMod 7)[X] := X^4 + 6*X^3 + X^2 + 6*X + 2

private lemma a5f7_deriv : a5f7.derivative = 5 * X^4 + 6 := by
  simp only [a5f7, derivative_add, derivative_mul, derivative_X, derivative_C, derivative_pow,
    derivative_ofNat, derivative_natCast, zero_mul, mul_one, zero_add, add_zero]
  rw [C_natCast_mul]
  norm_num

/-- The recorded mod-`7` separability Bezout certificate. -/
private lemma a5f7_bezout : u7 * a5f7 + v7 * a5f7.derivative = 1 := by
  rw [a5f7_deriv]
  simp only [u7, v7, a5f7]
  ring_nf
  reduce_mod_char

private lemma a5f7_sep : (a5f.map (Int.castRingHom (ZMod 7))).Separable := by
  rw [a5f_mod7]
  exact separable_of_bezout a5f7_bezout

/-- The three factors of `f mod 7`, in the order `X + 2`, `X + 3`, `X ^ 3 + 2X ^ 2 + 5X + 5`. -/
private def fact7 : Fin 3 → (ZMod 7)[X]
  | 0 => X + 2
  | 1 => X + 3
  | 2 => X^3 + 2*X^2 + 5*X + 5

private def fact7deg : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 3

private lemma a5f7_fac : a5f7 = C 1 * ∏ i ∈ (Finset.univ : Finset (Fin 3)), fact7 i := by
  rw [show a5f7 = (X^5 + 6 * X + 2 : (ZMod 7)[X]) from rfl]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [fact7, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.prod_univ_one]
  rw [show (C (1 : ZMod 7) : (ZMod 7)[X]) = 1 from rfl]
  ring_nf
  reduce_mod_char

private lemma fact7_monic : ∀ i : Fin 3, (fact7 i).Monic := by
  intro i
  fin_cases i <;> simp only [fact7] <;> monicity!

private lemma fact7_deg (i : Fin 3) : (fact7 i).natDegree = fact7deg i := by
  fin_cases i <;> simp only [fact7, fact7deg] <;> compute_degree!

private lemma fact7_no_roots : ∀ x : ZMod 7,
    ¬ (X^3 + 2*X^2 + 5*X + 5 : (ZMod 7)[X]).IsRoot x := by
  intro x
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  decide +revert

private lemma fact7_irred : ∀ i : Fin 3, Irreducible (fact7 i) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro i
  fin_cases i
  · simp only [fact7]
    exact irreducible_X_add_C' 2
  · simp only [fact7]
    exact irreducible_X_add_C' 3
  · simp only [fact7]
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fact7_no_roots
    have h : (X^3 + 2*X^2 + 5*X + 5 : (ZMod 7)[X]).natDegree = 3 := by compute_degree!
    rw [Finset.mem_Icc, h]
    norm_num

/-- The degree multiset of the normalized factors of `f mod 7`. -/
private lemma a5f7_filter :
    ((UniqueFactorizationMonoid.normalizedFactors a5f7).map Polynomial.natDegree).filter
        (2 ≤ ·) = ([3] : Multiset ℕ) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [normalizedFactors_natDegree_eq_of_prod_factorization (s := Finset.univ)
    (f := a5f7) (c := 1) (g := fact7) a5f7_fac one_ne_zero (fun i _ => fact7_monic i)
    (fun i _ => fact7_irred i)]
  rw [show (Finset.univ : Finset (Fin 3)).val.map (fun i => (fact7 i).natDegree) =
      (Finset.univ : Finset (Fin 3)).val.map fact7deg from
    Multiset.map_congr rfl (fun i _ => fact7_deg i)]
  decide

/-! ### The reduction mod `23`: separability certificate and factorization `1 + 2 + 2` -/

private def a5f23 : (ZMod 23)[X] := X^5 + 20 * X + 16

private lemma a5f_mod23 : a5f.map (Int.castRingHom (ZMod 23)) = a5f23 := by
  simp only [a5f, a5f23, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rfl

private def u23 : (ZMod 23)[X] := 2*X^3 + 21*X^2 + 2*X + 21

private def v23 : (ZMod 23)[X] := 18*X^4 + 5*X^3 + 18*X^2 + 5*X + 12

private lemma a5f23_deriv : a5f23.derivative = 5 * X^4 + 20 := by
  simp only [a5f23, derivative_add, derivative_mul, derivative_X, derivative_C, derivative_pow,
    derivative_ofNat, derivative_natCast, zero_mul, mul_one, zero_add, add_zero]
  rw [C_natCast_mul]
  norm_num

/-- The recorded mod-`23` separability Bezout certificate. -/
private lemma a5f23_bezout : u23 * a5f23 + v23 * a5f23.derivative = 1 := by
  rw [a5f23_deriv]
  simp only [u23, v23, a5f23]
  ring_nf
  reduce_mod_char

private lemma a5f23_sep : (a5f.map (Int.castRingHom (ZMod 23))).Separable := by
  rw [a5f_mod23]
  exact separable_of_bezout a5f23_bezout

/-- The three factors of `f mod 23`: `X + 17`, `X ^ 2 + 12X + 14`, `X ^ 2 + 17X + 2`. -/
private def fact23 : Fin 3 → (ZMod 23)[X]
  | 0 => X + 17
  | 1 => X^2 + 12*X + 14
  | 2 => X^2 + 17*X + 2

private def fact23deg : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2

private lemma a5f23_fac : a5f23 = C 1 * ∏ i ∈ (Finset.univ : Finset (Fin 3)), fact23 i := by
  rw [show a5f23 = (X^5 + 20 * X + 16 : (ZMod 23)[X]) from rfl]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [fact23, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.prod_univ_one]
  rw [show (C (1 : ZMod 23) : (ZMod 23)[X]) = 1 from rfl]
  ring_nf
  reduce_mod_char

private lemma fact23_monic : ∀ i : Fin 3, (fact23 i).Monic := by
  intro i
  fin_cases i <;> simp only [fact23] <;> monicity!

private lemma fact23_deg (i : Fin 3) : (fact23 i).natDegree = fact23deg i := by
  fin_cases i <;> simp only [fact23, fact23deg] <;> compute_degree!

private lemma fact23_no_roots1 : ∀ x : ZMod 23,
    ¬ (X^2 + 12*X + 14 : (ZMod 23)[X]).IsRoot x := by
  intro x
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  decide +revert

private lemma fact23_no_roots2 : ∀ x : ZMod 23,
    ¬ (X^2 + 17*X + 2 : (ZMod 23)[X]).IsRoot x := by
  intro x
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  decide +revert

private lemma fact23_irred : ∀ i : Fin 3, Irreducible (fact23 i) := by
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  intro i
  fin_cases i
  · simp only [fact23]
    exact irreducible_X_add_C' 17
  · simp only [fact23]
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fact23_no_roots1
    have h : (X^2 + 12*X + 14 : (ZMod 23)[X]).natDegree = 2 := by compute_degree!
    rw [Finset.mem_Icc, h]
    norm_num
  · simp only [fact23]
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fact23_no_roots2
    have h : (X^2 + 17*X + 2 : (ZMod 23)[X]).natDegree = 2 := by compute_degree!
    rw [Finset.mem_Icc, h]
    norm_num

private lemma a5f23_filter :
    ((UniqueFactorizationMonoid.normalizedFactors a5f23).map Polynomial.natDegree).filter
        (2 ≤ ·) = ([2, 2] : Multiset ℕ) := by
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [normalizedFactors_natDegree_eq_of_prod_factorization (s := Finset.univ)
    (f := a5f23) (c := 1) (g := fact23) a5f23_fac one_ne_zero (fun i _ => fact23_monic i)
    (fun i _ => fact23_irred i)]
  rw [show (Finset.univ : Finset (Fin 3)).val.map (fun i => (fact23 i).natDegree) =
      (Finset.univ : Finset (Fin 3)).val.map fact23deg from
    Multiset.map_congr rfl (fun i _ => fact23_deg i)]
  decide

/-! ### Frobenius elements of orders `2`, `3`, `5` -/

/-- From a Frobenius element whose cycle type has least common multiple `p` we get
`p ∣ |Gal|`. -/
private lemma dvd_natCard_of_cycleType {p : ℕ}
    [DecidableEq (a5fQ.rootSet a5fQ.SplittingField)] {φ : a5fQ.Gal}
    (hφ : (rootAction a5fQ φ).cycleType.lcm = p) : p ∣ Nat.card a5fQ.Gal := by
  have h1 : orderOf (rootAction a5fQ φ) = p := by
    rw [← Equiv.Perm.lcm_cycleType (rootAction a5fQ φ), hφ]
  rw [← h1, orderOf_injective (rootAction a5fQ) (rootAction_injective a5fQ) φ]
  exact orderOf_dvd_natCard φ

private lemma a5f3_sep : (a5f.map (Int.castRingHom (ZMod 3))).Separable := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [a5f_mod3]
  exact PerfectField.separable_of_irreducible a5f3_irreducible

private lemma a5f5_dvd : 5 ∣ Nat.card a5fQ.Gal := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨φ, hφ⟩ := exists_frobenius_cycleType_eq_factorizationType
    (f := a5f) a5f_monic a5f_irred a5f3_sep
  refine dvd_natCard_of_cycleType (p := 5) (φ := φ) ?_
  rw [hφ, a5f_mod3]
  have hnf : UniqueFactorizationMonoid.normalizedFactors a5f3 = {a5f3} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible a5f3_irreducible,
      a5f3_monic.normalize_eq_self]
  rw [hnf, Multiset.map_singleton, a5f3_natDegree]
  decide

private lemma a5f3_dvd : 3 ∣ Nat.card a5fQ.Gal := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨φ, hφ⟩ := exists_frobenius_cycleType_eq_factorizationType
    (f := a5f) a5f_monic a5f_irred a5f7_sep
  refine dvd_natCard_of_cycleType (p := 3) (φ := φ) ?_
  rw [hφ, a5f_mod7, a5f7_filter]
  decide

private lemma a5f2_dvd : 2 ∣ Nat.card a5fQ.Gal := by
  classical
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨φ, hφ⟩ := exists_frobenius_cycleType_eq_factorizationType
    (f := a5f) a5f_monic a5f_irred a5f23_sep
  refine dvd_natCard_of_cycleType (p := 2) (φ := φ) ?_
  rw [hφ, a5f_mod23, a5f23_filter]
  decide

/-! ### Pinning the Galois group to `A₅` and realizing it -/

/-- The order of the splitting field is divisible by `30`. -/
private lemma a5f30_dvd : 30 ∣ Nat.card a5fQ.Gal := by
  have h6 : 6 ∣ Nat.card a5fQ.Gal := by
    have h := Nat.lcm_dvd a5f2_dvd a5f3_dvd
    rwa [show Nat.lcm 2 3 = 6 from by norm_num [Nat.lcm]] at h
  have h := Nat.lcm_dvd h6 a5f5_dvd
  rwa [show Nat.lcm 6 5 = 30 from by norm_num [Nat.lcm]] at h

/-- **The realization.**  The splitting field of `X ^ 5 + 20 * X + 16` is a Galois extension of
`ℚ` with group `A₅` (the transported permutation action on the five roots is even by the square
discriminant, contains elements of orders `2, 3, 5`, and an index-two subgroup of the simple group
`A₅` would be normal). -/
theorem isRealizable_alternatingGroup_fin_five : IsRealizable ℚ (alternatingGroup (Fin 5)) := by
  classical
  have heven : ∀ σ : a5fQ.Gal,
      rootAction a5fQ σ ∈ alternatingGroup (a5fQ.rootSet a5fQ.SplittingField) :=
    (rootAction_mem_alternatingGroup_iff_isSquare_discr a5fQ a5fQ_monic a5fQ_sep
      (by norm_num)).mpr a5fQ_discr_sq
  let L := a5fQ.SplittingField
  have hcard_roots : Fintype.card (a5fQ.rootSet L) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree a5fQ_sep (SplittingField.splits a5fQ),
      a5fQ_natDegree]
  let e : a5fQ.rootSet L ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_roots
  let ψ : a5fQ.Gal →* Equiv.Perm (Fin 5) :=
    (e.permCongrHom : Equiv.Perm (a5fQ.rootSet L) →* Equiv.Perm (Fin 5)).comp
      (rootAction a5fQ)
  have hmem : ∀ σ, ψ σ ∈ alternatingGroup (Fin 5) := by
    intro σ
    show Equiv.Perm.sign (e.permCongr (rootAction a5fQ σ)) = 1
    rw [Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp (heven σ)
  let ψA : a5fQ.Gal →* alternatingGroup (Fin 5) := ψ.codRestrict _ hmem
  have hψA_inj : Function.Injective ψA := by
    intro σ τ h
    apply rootAction_injective a5fQ
    apply e.permCongrHom.injective
    exact congrArg Subtype.val h
  have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h := two_mul_nat_card_alternatingGroup (α := Fin 5)
    have h2 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      norm_num
    rw [h2] at h
    omega
  have hrange : Nat.card ψA.range = Nat.card a5fQ.Gal := by
    let rngEquiv : a5fQ.Gal ≃ ψA.range :=
      { toFun := fun σ => ⟨ψA σ, ⟨σ, rfl⟩⟩
        invFun := fun y => y.2.choose
        left_inv := fun σ =>
          hψA_inj ((⟨ψA σ, ⟨σ, rfl⟩⟩ : ψA.range).2.choose_spec)
        right_inv := fun y => Subtype.ext y.2.choose_spec }
    exact (Nat.card_congr rngEquiv).symm
  have hcard_le : Nat.card a5fQ.Gal ≤ 60 := by
    calc Nat.card a5fQ.Gal = Nat.card ψA.range := hrange.symm
      _ ≤ Nat.card (alternatingGroup (Fin 5)) :=
          Nat.card_le_card_of_injective (fun x : ψA.range => x.1) Subtype.val_injective
      _ = 60 := hA
  have hne30 : Nat.card a5fQ.Gal ≠ 30 := by
    intro h30
    have hrange30 : Nat.card ψA.range = 30 := by rw [hrange, h30]
    have hidx : ψA.range.index = 2 := by
      have h := Subgroup.card_mul_index (H := ψA.range)
      rw [hrange30, hA] at h
      omega
    haveI : ψA.range.Normal := Subgroup.normal_of_index_eq_two hidx
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (by simp)
      (N := ψA.range) with hbot | htop
    · rw [hbot] at hrange30
      have h1 : Nat.card (⊥ : Subgroup (alternatingGroup (Fin 5))) = 1 := Subgroup.card_bot
      omega
    · rw [htop, Subgroup.card_top, hA] at hrange30
      omega
  have hcard60 : Nat.card a5fQ.Gal = 60 := by
    obtain ⟨k, hk⟩ := a5f30_dvd
    have hpos : 0 < Nat.card a5fQ.Gal := Nat.card_pos
    have hk2 : k = 1 ∨ k = 2 := by omega
    rcases hk2 with rfl | rfl
    · omega
    · omega
  have hbij : Function.Bijective ψA := by
    refine ⟨hψA_inj, ?_⟩
    have htop : ψA.range = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [hrange, hcard60, hA]
    exact MonoidHom.range_eq_top.mp htop
  refine ⟨⟨{
    L := a5fQ.SplittingField
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := IsGalois.of_separable_splitting_field a5fQ_sep
    iso := (MulEquiv.ofBijective ψA hbij).symm.trans (galEquivAut a5fQ) }⟩⟩


end

end InverseGalois
