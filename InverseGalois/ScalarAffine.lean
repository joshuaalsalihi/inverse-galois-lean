module

public import InverseGalois
public import InverseGalois.QuotientClosure
public import InverseGalois.DirectProducts
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Scalar semidirect products `A ⋊ (ZMod n)ˣ` and cyclic holomorphs over `ℚ`

This module realizes over `ℚ` the infinite nonabelian family of scalar semidirect products
`A ⋊ (ZMod n)ˣ` for every finite abelian group `A` (in any universe) and every positive integer
`n` divisible by the exponent of `A`, where `u ∈ (ZMod n)ˣ` acts on `A` by `a ↦ a ^ u.val`.

## Construction

1. **Unramified Eisenstein irreducibility** (`irreducible_X_pow_sub_prime_of_not_dvd_discr`):
   For any number field `K`, any `n ≥ 1`, and any rational prime `p` not dividing
   `NumberField.discr K`, the binomial `X ^ n - p` is irreducible over `K`.  Indeed, any prime
   ideal `P` of `𝓞 K` lying over `(p)` does not divide `differentIdeal ℤ (𝓞 K)`, hence is
   unramified (`P.ramificationIdx ℤ = 1`), so `p ∈ P \ P ^ 2`; monic factors over `K` descend to
   `𝓞 K` by `IsIntegrallyClosed.eq_map_mul_C_of_dvd`, and reduction modulo `P` yields `p ∈ P ^ 2`.
2. **Kummer-over-cyclotomic towers**:
   Starting from `K₀ = CyclotomicField n ℚ`, we iteratively pick a prime `pⱼ > |discr Kⱼ|` and
   adjoin a root of `X ^ n - pⱼ`.  Since `ζₙ ∈ K₀`, each step is Galois of degree `n`, and after
   `k` steps the Galois group is isomorphic to `(Fin k → Multiplicative (ZMod n)) ⋊ (ZMod n)ˣ`.
3. **Equivariant quotienting**:
   Any finite abelian group `A` of exponent dividing `n` admits a `(ZMod n)ˣ`-equivariant
   surjection from `Fin k → Multiplicative (ZMod n)` (for `k = |A|`), so `isRealizable_of_surjective`
   yields `A ⋊ (ZMod n)ˣ`.

## Main results

* `InverseGalois.irreducible_X_pow_sub_prime_of_not_dvd_discr`: `X ^ n - p` is irreducible over `K`
  whenever `p` is prime and `p ∤ discr K`.
* `InverseGalois.isRealizable_scalar_semidirect`: `A ⋊[zmodUnitsAction n A hexp] (ZMod n)ˣ` is
  realizable over `ℚ` for every finite abelian `A` of exponent dividing `n`.
* `InverseGalois.isRealizable_affine_zmod`: the affine group `Multiplicative (ZMod n) ⋊ (ZMod n)ˣ`
  (including all prime Frobenius groups `F_{p(p-1)}`) is realizable over `ℚ` for all `n ≥ 1`.
* `InverseGalois.isRealizable_holomorph_of_isCyclic`: the holomorph `G ⋊ MulAut G` of every finite
  cyclic group `G` (in any universe) is realizable over `ℚ`.
* `InverseGalois.isRealizable_generalizedDihedral_of_pow_four` and
  `InverseGalois.isRealizable_generalizedDihedral_of_pow_six`: the generalized dihedral group
  `A ⋊ C₂` is realizable over `ℚ` for every finite abelian `A` of exponent dividing `4` or `6`.
* `InverseGalois.isRealizable_dihedralGroup_six`: `DihedralGroup 6` (order `12`) is realizable over `ℚ`.
* `InverseGalois.isRealizable_scalar_semidirect_prod_commGroup` and
  `InverseGalois.isRealizable_holomorph_of_isCyclic_prod_commGroup`: direct products with arbitrary
  finite abelian groups.
-/

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

@[expose] public section

namespace InverseGalois

open Polynomial IntermediateField NumberField
open scoped NumberField

universe u v

/-! ## Section 1: Unramified prime irreducibility of `X ^ n - p` over number fields -/

/-- If `K` is a number field and `p` is a rational prime not dividing `NumberField.discr K`,
then there is a maximal ideal `P` of `𝓞 K` with `(p : 𝓞 K) ∈ P` and `(p : 𝓞 K) ∉ P ^ 2`. -/
private lemma exists_maximal_mem_not_mem_sq_of_not_dvd_discr
    {K : Type u} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr K) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ (p : 𝓞 K) ∈ P ∧ (p : 𝓞 K) ∉ P ^ 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ne0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  haveI hpI_prime : pI.IsPrime := (Ideal.span_singleton_prime hp_ne0).mpr hpZ
  have hpI_ne_bot : pI ≠ ⊥ := by
    intro hbot
    have hmem : (p : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
    exact hp_ne0 (Ideal.mem_bot.mp hmem)
  haveI hpI_max : pI.IsMaximal := hpI_prime.isMaximal hpI_ne_bot
  obtain ⟨⟨P, hP_over⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) pI
  haveI : P.IsPrime := hP_over.1
  haveI : P.LiesOver pI := hP_over.2
  haveI hP_max : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P pI
  have hp_map : pI.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hp_mem : (p : 𝓞 K) ∈ P := by
    have hle : Ideal.span {(p : 𝓞 K)} ≤ P := by
      rw [← hp_map]
      exact Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (p := pI) (P := P)).le
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  -- `P` cannot divide `differentIdeal ℤ (𝓞 K)`, since `p ∣ absNorm P`.
  have hP_ndvd_diff : ¬ P ∣ differentIdeal ℤ (𝓞 K) := by
    intro hdvd
    have hle_diff : differentIdeal ℤ (𝓞 K) ≤ P := Ideal.dvd_iff_le.mp hdvd
    have hnorm_dvd_discr : Ideal.absNorm P ∣ (NumberField.discr K).natAbs := by
      rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
      exact Ideal.absNorm_dvd_absNorm_of_le hle_diff
    have hspan_le : Ideal.span {(p : 𝓞 K)} ≤ P :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
    have hnorm_dvd_pow : Ideal.absNorm P ∣ p ^ Module.finrank ℤ (𝓞 K) := by
      have h1 : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
        Ideal.absNorm_dvd_absNorm_of_le hspan_le
      rw [Ideal.absNorm_span_singleton] at h1
      have hcast : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
      rw [hcast, Algebra.norm_algebraMap] at h1
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
    have hnorm_ne_one : Ideal.absNorm P ≠ 1 := by
      intro h1
      exact hP_max.ne_top ((Ideal.absNorm_eq_one_iff).mp h1)
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hnorm_ne_one
    have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd hnorm_dvd_pow)
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hq_dvd_p
    have hp_dvd_nat : p ∣ (NumberField.discr K).natAbs :=
      hq_eq ▸ dvd_trans hq_dvd hnorm_dvd_discr
    exact hndvd (Int.natCast_dvd.mpr hp_dvd_nat)
  haveI hunram : Algebra.IsUnramifiedAt ℤ P :=
    (not_dvd_differentIdeal_iff (A := ℤ) (B := 𝓞 K) (P := P)).mp hP_ndvd_diff
  have hram : P.ramificationIdx ℤ = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (q := P) (R := ℤ)).mpr hunram
  have hram' : pI.ramificationIdx' P = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx pI P hpI_ne_bot, hram]
  have hnot_le_sq : ¬ pI.map (algebraMap ℤ (𝓞 K)) ≤ P ^ 2 := by
    have hiff := Ideal.ramificationIdx'_ne_one_iff (p := pI) (P := P)
      (Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (p := pI) (P := P)).le)
    intro hle
    exact (hiff.mpr hle) hram'
  refine ⟨P, hP_max, hp_mem, ?_⟩
  intro hmem_sq
  apply hnot_le_sq
  rw [hp_map]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem_sq)

/-- Over a field, any nonconstant divisor of `X ^ n` has zero constant term. -/
private lemma coeff_zero_eq_zero_of_dvd_X_pow {F : Type*} [Field F] {q : F[X]} {n : ℕ}
    (hq_deg : 1 ≤ q.natDegree) (hdvd : q ∣ X ^ n) : q.coeff 0 = 0 := by
  have hq_ne0 : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq_deg
    omega
  have hq_nu : ¬ IsUnit q := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne0
  have hr_dvd_X : r ∣ X := hr_irr.prime.dvd_of_dvd_pow (dvd_trans hr_dvd hdvd)
  obtain ⟨u, hu⟩ := hr_dvd_X
  have hu_unit : IsUnit u := (Polynomial.irreducible_X.isUnit_or_isUnit hu).resolve_left hr_irr.not_isUnit
  obtain ⟨u', rfl⟩ := hu_unit
  have hX_dvd_r : X ∣ r := ⟨(u'⁻¹ : (F[X])ˣ), by
    rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
  exact Polynomial.X_dvd_iff.mp (dvd_trans hX_dvd_r hr_dvd)

/-- If `K` is a number field and `p` is a rational prime not dividing `NumberField.discr K`,
then `X ^ n - p` is irreducible over `K` for every `n ≥ 1`. -/
theorem irreducible_X_pow_sub_prime_of_not_dvd_discr
    {K : Type u} [Field K] [NumberField K] {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr K) :
    Irreducible (X ^ n - C (p : K) : K[X]) := by
  obtain ⟨P, hP_max, hp_mem, hp_not_sq⟩ :=
    exists_maximal_mem_not_mem_sq_of_not_dvd_discr (K := K) hp hndvd
  haveI : P.IsMaximal := hP_max
  have hn0 : n ≠ 0 := by omega
  let fO : (𝓞 K)[X] := X ^ n - C (p : 𝓞 K)
  let fK : K[X] := X ^ n - C (p : K)
  have hfO_monic : fO.Monic := Polynomial.monic_X_pow_sub_C (p : 𝓞 K) hn0
  have hfK_monic : fK.Monic := Polynomial.monic_X_pow_sub_C (p : K) hn0
  have hf_map : fO.map (algebraMap (𝓞 K) K) = fK := by
    simp [fO, fK]
  have hfK_deg : fK.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hfK_deg] at h0
    omega
  · intro g h hgh
    by_contra hboth
    push Not at hboth
    obtain ⟨hg_nu, hh_nu⟩ := hboth
    have hg_ne0 : g ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hgh; exact hfK_monic.ne_zero hgh
    have hh_ne0 : h ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hgh; exact hfK_monic.ne_zero hgh
    have hg_lc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne0
    have hh_lc : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne0
    have hg_deg : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      exact hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg_ne0, h0]; rfl))
    have hh_deg : 1 ≤ h.natDegree := by
      by_contra hlt
      have h0 : h.natDegree = 0 := by omega
      exact hh_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hh_ne0, h0]; rfl))
    -- Normalize `g` and `h` to monic factors `g₁, h₁`.
    let g₁ : K[X] := C g.leadingCoeff⁻¹ * g
    let h₁ : K[X] := C h.leadingCoeff⁻¹ * h
    have hg₁_monic : g₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hg_lc]
    have hh₁_monic : h₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hh_lc]
    have hlc_mul : g.leadingCoeff * h.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hgh, hfK_monic.leadingCoeff]
    have hgh₁ : fK = g₁ * h₁ := by
      calc fK = g * h := hgh
        _ = C (g.leadingCoeff⁻¹ * h.leadingCoeff⁻¹) * (g * h) := by
            have hinv : g.leadingCoeff⁻¹ * h.leadingCoeff⁻¹ = 1 := by
              rw [← mul_inv, hlc_mul, inv_one]
            rw [hinv, map_one, one_mul]
        _ = g₁ * h₁ := by
            simp only [g₁, h₁, map_mul]
            ring
    have hg₁_deg : 1 ≤ g₁.natDegree := by
      have : g₁.natDegree = g.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero hg_lc)
      omega
    have hh₁_deg : 1 ≤ h₁.natDegree := by
      have : h₁.natDegree = h.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero hh_lc)
      omega
    -- Descend `g₁, h₁` from `K[X]` to `(𝓞 K)[X]` via integral closedness of `𝓞 K`.
    have hg₁_dvd : g₁ ∣ fO.map (algebraMap (𝓞 K) K) := ⟨h₁, by rw [hf_map, hgh₁]⟩
    have hh₁_dvd : h₁ ∣ fO.map (algebraMap (𝓞 K) K) := ⟨g₁, by rw [hf_map, hgh₁, mul_comm]⟩
    obtain ⟨g₀, hg₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hfO_monic hg₁_dvd
    obtain ⟨h₀, hh₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hfO_monic hh₁_dvd
    rw [hg₁_monic.leadingCoeff, map_one, mul_one] at hg₀
    rw [hh₁_monic.leadingCoeff, map_one, mul_one] at hh₀
    have hinj : Function.Injective (algebraMap (𝓞 K) K) :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K
    have hfO_eq : fO = g₀ * h₀ := by
      apply Polynomial.map_injective (algebraMap (𝓞 K) K) hinj
      rw [Polynomial.map_mul, hg₀, hh₀, hf_map, hgh₁]
    have hg₀_deg : g₀.natDegree = g₁.natDegree := by
      rw [← hg₀, Polynomial.natDegree_map_eq_of_injective hinj]
    have hh₀_deg : h₀.natDegree = h₁.natDegree := by
      rw [← hh₀, Polynomial.natDegree_map_eq_of_injective hinj]
    have hg₀_monic : g₀.Monic := by
      rw [Polynomial.Monic]
      apply hinj
      rw [map_one, ← Polynomial.leadingCoeff_map_of_injective hinj, hg₀, hg₁_monic.leadingCoeff]
    have hh₀_monic : h₀.Monic := by
      rw [Polynomial.Monic]
      apply hinj
      rw [map_one, ← Polynomial.leadingCoeff_map_of_injective hinj, hh₀, hh₁_monic.leadingCoeff]
    -- Reduce modulo the maximal ideal `P`.
    let π : 𝓞 K →+* 𝓞 K ⧸ P := Ideal.Quotient.mk P
    letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    let gP : (𝓞 K ⧸ P)[X] := g₀.map π
    let hP : (𝓞 K ⧸ P)[X] := h₀.map π
    have hfP : fO.map π = X ^ n := by
      have hp0 : π (p : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
      dsimp only [fO]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hp0,
        map_zero, sub_zero]
    have hmulP : gP * hP = X ^ n := by
      rw [← Polynomial.map_mul, ← hfO_eq, hfP]
    have hgP_deg : 1 ≤ gP.natDegree := by
      rw [hg₀_monic.natDegree_map π, hg₀_deg]; exact hg₁_deg
    have hhP_deg : 1 ≤ hP.natDegree := by
      rw [hh₀_monic.natDegree_map π, hh₀_deg]; exact hh₁_deg
    have hgP_c0 : gP.coeff 0 = 0 := coeff_zero_eq_zero_of_dvd_X_pow hgP_deg ⟨hP, hmulP.symm⟩
    have hhP_c0 : hP.coeff 0 = 0 :=
      coeff_zero_eq_zero_of_dvd_X_pow hhP_deg ⟨gP, by rw [mul_comm]; exact hmulP.symm⟩
    have hg₀_mem : g₀.coeff 0 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [gP, Polynomial.coeff_map] using hgP_c0
    have hh₀_mem : h₀.coeff 0 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [hP, Polynomial.coeff_map] using hhP_c0
    have hnegp : -(p : 𝓞 K) = g₀.coeff 0 * h₀.coeff 0 := by
      have hc := congrArg (fun q : (𝓞 K)[X] => q.coeff 0) hfO_eq
      rw [Polynomial.mul_coeff_zero] at hc
      have hf0 : fO.coeff 0 = -(p : 𝓞 K) := by
        dsimp only [fO]
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h => absurd h.symm hn0),
          ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_sub]
      rw [hf0] at hc
      exact hc
    have hmem_sq : -(p : 𝓞 K) ∈ P ^ 2 := by
      rw [hnegp, pow_two]
      exact Ideal.mul_mem_mul hg₀_mem hh₀_mem
    exact hp_not_sq (neg_mem_iff.mp hmem_sq)

/-! ## Section 2: Kummer-over-cyclotomic towers -/

/-- If `L` contains a primitive `n`-th root of unity `ζ` and a nonzero `n`-th root `β` of `c`,
then `X ^ n - C c` splits in `L`. -/
private lemma splits_X_pow_sub_C_of_root {L : Type*} [Field L] {n : ℕ} [NeZero n]
    {ζ β c : L} (hζ : IsPrimitiveRoot ζ n) (hβ : β ≠ 0) (hβn : β ^ n = c) :
    (X ^ n - C c : L[X]).Splits := by
  classical
  have hn0 : n ≠ 0 := NeZero.ne n
  let f : L[X] := X ^ n - C c
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C c hn0
  have hf_deg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  let g : Fin n → L := fun j => ζ ^ (j : ℕ) * β
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hpow : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_right_cancel₀ hβ hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt hpow)
  have hg_mem : ∀ j : Fin n, g j ∈ f.roots.toFinset := by
    intro j
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_monic.ne_zero, Polynomial.IsRoot.def]
    simp only [f, g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hβn,
      sub_self]
  have hsub : Finset.univ.image g ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact hg_mem j
  have hle1 : n ≤ f.roots.toFinset.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have hle3 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  change f.Splits
  rw [Polynomial.splits_iff_card_roots]
  omega

/-- Inductively construct a Galois number field `L / ℚ` of degree `n ^ k * φ(n)` generated by a
primitive `n`-th root of unity `ζ` and `n`-th roots `α 0, ..., α (k-1)` of nonzero rationals. -/
private lemma exists_tower_affine (n : ℕ) [NeZero n] (k : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (ζ : L) (α : Fin k → L) (ps : Fin k → ℚ),
      IsPrimitiveRoot ζ n ∧
      (∀ i, ps i ≠ 0) ∧
      (∀ i, (α i) ^ n = algebraMap ℚ L (ps i)) ∧
      IntermediateField.adjoin ℚ (insert ζ (Set.range α)) = ⊤ ∧
      Module.finrank ℚ L = n ^ k * n.totient := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn0 : n ≠ 0 := NeZero.ne n
  induction k with
  | zero =>
    let L := CyclotomicField n ℚ
    haveI hcyc : IsCyclotomicExtension {n} ℚ L := by
      have hsub : CyclotomicField.algebra n ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
      have hraw := CyclotomicField.isCyclotomicExtension n ℚ
      rw [hsub] at hraw
      exact hraw
    haveI : NumberField L := IsCyclotomicExtension.numberField {n} ℚ L
    haveI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
    obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ L (Set.mem_singleton n) hn0
    have hadj_alg : Algebra.adjoin ℚ ({ζ} : Set L) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    have hadj_if : IntermediateField.adjoin ℚ (insert ζ (Set.range (Fin.elim0 : Fin 0 → L))) = ⊤ := by
      have hset : insert ζ (Set.range (Fin.elim0 : Fin 0 → L)) = ({ζ} : Set L) := by
        ext x; simp
      rw [hset]
      apply IntermediateField.toSubalgebra_injective
      rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
            (fun x _ => Algebra.IsAlgebraic.isAlgebraic x),
          IntermediateField.top_toSubalgebra, hadj_alg]
    have hfin : Module.finrank ℚ L = n ^ 0 * n.totient := by
      rw [pow_zero, one_mul]
      exact IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hn_pos)
    exact ⟨L, inferInstance, inferInstance, inferInstance, ζ, Fin.elim0, Fin.elim0,
      hζ, fun i => i.elim0, fun i => i.elim0, hadj_if, hfin⟩
  | succ k ih =>
    obtain ⟨L, hFL, hNL, hGalL, ζ, α, ps, hζ, hps_ne, hαn, hadj, hfinL⟩ := ih
    letI : Field L := hFL
    letI : NumberField L := hNL
    letI : IsGalois ℚ L := hGalL
    -- Pick a prime `p > |discr L|`, hence `p ∤ discr L`.
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes ((NumberField.discr L).natAbs + 1)
    have hndvd : ¬ (p : ℤ) ∣ NumberField.discr L := by
      intro hdvd
      have hdvd_nat : p ∣ (NumberField.discr L).natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < (NumberField.discr L).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
      have hle : p ≤ (NumberField.discr L).natAbs := Nat.le_of_dvd hpos hdvd_nat
      omega
    let q : L[X] := X ^ n - C (p : L)
    have hq_irr : Irreducible q :=
      irreducible_X_pow_sub_prime_of_not_dvd_discr (K := L) hn_pos hp_prime hndvd
    haveI : Fact (Irreducible q) := ⟨hq_irr⟩
    let L' : Type := AdjoinRoot q
    haveI : CharZero (AdjoinRoot q) :=
      charZero_of_injective_algebraMap (algebraMap L (AdjoinRoot q)).injective
    haveI : IsScalarTower ℚ L (AdjoinRoot q) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    let pb := AdjoinRoot.powerBasis hq_irr.ne_zero
    have hfin_step : Module.finrank L (AdjoinRoot q) = n := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim hq_irr.ne_zero]
      exact Polynomial.natDegree_X_pow_sub_C
    haveI : FiniteDimensional L (AdjoinRoot q) :=
      Module.finite_of_finrank_pos (by rw [hfin_step]; exact hn_pos)
    haveI : FiniteDimensional ℚ (AdjoinRoot q) := FiniteDimensional.trans ℚ L (AdjoinRoot q)
    haveI : NumberField (AdjoinRoot q) := NumberField.mk
    have hfinL' : Module.finrank ℚ L' = n ^ (k + 1) * n.totient := by
      have hmul := Module.finrank_mul_finrank ℚ L (AdjoinRoot q)
      rw [hfinL, hfin_step] at hmul
      calc Module.finrank ℚ (AdjoinRoot q) = n ^ k * n.totient * n := hmul.symm
        _ = n ^ (k + 1) * n.totient := by rw [pow_succ]; ring
    -- Define the generators `ζ'` and `α' : Fin (k + 1) → L'`.
    let ι : L →+* L' := algebraMap L L'
    let ζ' : L' := ι ζ
    let β : L' := AdjoinRoot.root q
    have hζ' : IsPrimitiveRoot ζ' n := hζ.map_of_injective ι.injective
    have hβn : β ^ n = algebraMap ℚ L' (p : ℚ) := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of q) β q = 0 := AdjoinRoot.eval₂_root q
      simp only [q, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C] at h0
      have h1 : β ^ n = AdjoinRoot.of q (p : L) := sub_eq_zero.mp h0
      rw [h1, map_natCast, map_natCast]
    let α' : Fin (k + 1) → L' := Fin.snoc (fun i => ι (α i)) β
    let ps' : Fin (k + 1) → ℚ := Fin.snoc ps (p : ℚ)
    have hps'_ne : ∀ i : Fin (k + 1), ps' i ≠ 0 := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [ps', hp_prime.ne_zero]
      · intro j
        simp [ps', hps_ne j]
    have hα'n : ∀ i : Fin (k + 1), (α' i) ^ n = algebraMap ℚ L' (ps' i) := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [α', ps'] using hβn
      · intro j
        simp only [α', ps', Fin.snoc_castSucc]
        rw [← map_pow, hαn j, ← IsScalarTower.algebraMap_apply ℚ L L']
    -- Show `IntermediateField.adjoin ℚ (insert ζ' (Set.range α')) = ⊤`.
    have hadj' : IntermediateField.adjoin ℚ (insert ζ' (Set.range α')) = ⊤ := by
      let E : IntermediateField ℚ L' :=
        IntermediateField.adjoin ℚ (insert ζ' (Set.range α'))
      rw [eq_top_iff]
      -- First, every element of `L` maps into `E`.
      have hL_le : ∀ y : L, ι y ∈ E := by
        let fAlg : L →ₐ[ℚ] L' := IsScalarTower.toAlgHom ℚ L L'
        let E₀ : IntermediateField ℚ L := E.comap fAlg
        have hE₀ : E₀ = ⊤ := by
          rw [eq_top_iff, ← hadj]
          refine IntermediateField.adjoin_le_iff.mpr ?_
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | ⟨j, rfl⟩
          · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert ζ' _)
          · refine IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ?_)
            refine ⟨j.castSucc, ?_⟩
            change α' j.castSucc = ι (α j)
            simp [α']
        intro y
        have hy : y ∈ E₀ := hE₀ ▸ trivial
        exact hy
      have hβ_mem : β ∈ E := by
        refine IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ?_)
        exact ⟨Fin.last k, by simp [α']⟩
      intro x hx
      clear hx
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      change AdjoinRoot.mk q g ∈ E
      rw [← AdjoinRoot.aeval_eq]
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add]
        exact E.add_mem ih₁ ih₂
      | monomial m c =>
        rw [Polynomial.aeval_monomial]
        exact E.mul_mem (hL_le c) (pow_mem hβ_mem m)
    -- Show `L' / ℚ` is Galois by exhibiting it as a splitting field over `ℚ`.
    let F : ℚ[X] := (X ^ n - 1) * ∏ i : Fin (k + 1), (X ^ n - C (ps' i))
    have hF_monic : F.Monic := by
      refine (Polynomial.monic_X_pow_sub_C (1 : ℚ) hn0).mul ?_
      exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_pow_sub_C (ps' i) hn0)
    have hF_splits : (F.map (algebraMap ℚ L')).Splits := by
      rw [Polynomial.map_mul, Polynomial.map_prod]
      refine Polynomial.Splits.mul ?_ ?_
      · have h1 : (X ^ n - 1 : ℚ[X]).map (algebraMap ℚ L') = X ^ n - C (1 : L') := by
          simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
        rw [h1]
        exact splits_X_pow_sub_C_of_root hζ' one_ne_zero (one_pow n)
      · refine Polynomial.Splits.prod fun i _ => ?_
        have hi : (X ^ n - C (ps' i)).map (algebraMap ℚ L') =
            X ^ n - C (algebraMap ℚ L' (ps' i)) := by
          simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        rw [hi]
        have hα'ne : α' i ≠ 0 := by
          intro h0
          have h1 := hα'n i
          rw [h0, zero_pow hn0] at h1
          exact hps'_ne i ((algebraMap ℚ L').injective (by rw [map_zero]; exact h1.symm))
        exact splits_X_pow_sub_C_of_root hζ' hα'ne (hα'n i)
    have hF_adjoin : IntermediateField.adjoin ℚ (F.rootSet L') = ⊤ := by
      rw [eq_top_iff, ← hadj']
      refine IntermediateField.adjoin_le_iff.mpr ?_
      intro x hx
      refine IntermediateField.subset_adjoin ℚ _ ?_
      rw [Polynomial.mem_rootSet_of_ne hF_monic.ne_zero]
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
      · simp only [F, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, hζ'.pow_eq_one,
          sub_self, zero_mul]
      · simp only [F, map_mul, map_prod]
        have hterm : Polynomial.aeval (α' i) (X ^ n - C (ps' i)) = 0 := by
          simp [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hα'n i]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hterm, mul_zero]
    haveI hsplitF : F.IsSplittingField ℚ L' :=
      isSplittingField_iff_intermediateField.mpr ⟨hF_splits, hF_adjoin⟩
    haveI hnormL' : Normal ℚ L' := Normal.of_isSplittingField F
    haveI hgalL' : IsGalois ℚ L' := isGalois_iff.mpr ⟨inferInstance, hnormL'⟩
    exact ⟨L', inferInstance, inferInstance, hgalL', ζ', α', ps',
      hζ', hps'_ne, hα'n, hadj', hfinL'⟩

/-! ## Section 3: The scalar action of `(ZMod n)ˣ` and Galois group identification -/

/-- For an element `a` of an abelian group with `a ^ n = 1`, `a ^ k` depends only on `k % n`. -/
private lemma pow_eq_pow_mod_of_pow_eq_one {A : Type u} [CommGroup A] {n : ℕ}
    (h : ∀ a : A, a ^ n = 1) (a : A) (k : ℕ) : a ^ (k % n) = a ^ k := by
  have hdiv := (Nat.div_add_mod k n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, h a, one_pow, one_mul]

/-- The underlying product equivalence for a semidirect product `N ⋊[φ] G ≃ N × G`. -/
private def semidirectEquivProd (N : Type*) (G : Type*) [Group N] [Group G]
    (φ : G →* MulAut N) : (N ⋊[φ] G) ≃ N × G where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- The scalar power automorphism `a ↦ a ^ u.val` on an abelian group `A` of exponent dividing `n`. -/
def zmodUnitMulAut (n : ℕ) [NeZero n] (A : Type u) [CommGroup A]
    (hexp : ∀ a : A, a ^ n = 1) (u : (ZMod n)ˣ) : MulAut A where
  toFun a := a ^ (u : ZMod n).val
  invFun a := a ^ ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val
  left_inv a := by
    dsimp only
    rw [← pow_mul, ← pow_eq_pow_mod_of_pow_eq_one hexp, ← ZMod.val_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
    by_cases hn1 : n = 1
    · subst hn1
      have ha1 : a = 1 := by simpa using hexp a
      simp [ha1]
    · haveI : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)⟩
      rw [ZMod.val_one, pow_one]
  right_inv a := by
    dsimp only
    rw [← pow_mul, ← pow_eq_pow_mod_of_pow_eq_one hexp, ← ZMod.val_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
    by_cases hn1 : n = 1
    · subst hn1
      have ha1 : a = 1 := by simpa using hexp a
      simp [ha1]
    · haveI : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)⟩
      rw [ZMod.val_one, pow_one]
  map_mul' a b := mul_pow a b _

/-- The scalar action of `(ZMod n)ˣ` on an abelian group `A` of exponent dividing `n`,
sending `u : (ZMod n)ˣ` to the automorphism `a ↦ a ^ (u : ZMod n).val`. -/
def zmodUnitsAction (n : ℕ) [NeZero n] (A : Type u) [CommGroup A]
    (hexp : ∀ a : A, a ^ n = 1) : (ZMod n)ˣ →* MulAut A where
  toFun := zmodUnitMulAut n A hexp
  map_one' := by
    refine MulEquiv.ext fun a => ?_
    change a ^ ((1 : (ZMod n)ˣ) : ZMod n).val = a
    by_cases hn1 : n = 1
    · subst hn1
      have ha1 : a = 1 := by simpa using hexp a
      simp [ha1]
    · haveI : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)⟩
      rw [Units.val_one, ZMod.val_one, pow_one]
  map_mul' u v := by
    refine MulEquiv.ext fun a => ?_
    change a ^ ((u * v : (ZMod n)ˣ) : ZMod n).val = (a ^ (v : ZMod n).val) ^ (u : ZMod n).val
    rw [Units.val_mul, ZMod.val_mul, pow_eq_pow_mod_of_pow_eq_one hexp, ← pow_mul, mul_comm]

@[simp]
theorem zmodUnitsAction_apply (n : ℕ) [NeZero n] (A : Type u) [CommGroup A]
    (hexp : ∀ a : A, a ^ n = 1) (u : (ZMod n)ˣ) (a : A) :
    zmodUnitsAction n A hexp u a = a ^ (u : ZMod n).val := rfl

/-- Every element of `Multiplicative (ZMod n)` has `n`-th power `1`. -/
theorem pow_eq_one_multiplicative_zmod (n : ℕ) (a : Multiplicative (ZMod n)) : a ^ n = 1 := by
  change Multiplicative.ofAdd (n • Multiplicative.toAdd a) = Multiplicative.ofAdd 0
  congr 1
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Every element of `Fin k → Multiplicative (ZMod n)` has `n`-th power `1`. -/
private theorem pow_eq_one_pi_multiplicative_zmod (n k : ℕ)
    (a : Fin k → Multiplicative (ZMod n)) : a ^ n = 1 := by
  ext i
  exact pow_eq_one_multiplicative_zmod n (a i)

/-- The canonical scalar action of `(ZMod n)ˣ` on `Multiplicative (ZMod n)`. -/
abbrev affineAction (n : ℕ) [NeZero n] : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) :=
  zmodUnitsAction n (Multiplicative (ZMod n)) (pow_eq_one_multiplicative_zmod n)

/-- Realize `(Fin k → Multiplicative (ZMod n)) ⋊ (ZMod n)ˣ` over `ℚ` using the Kummer tower. -/
private theorem isRealizable_pi_affine (n : ℕ) [NeZero n] (k : ℕ) :
    IsRealizable ℚ ((Fin k → Multiplicative (ZMod n)) ⋊[zmodUnitsAction n
      (Fin k → Multiplicative (ZMod n)) (pow_eq_one_pi_multiplicative_zmod n k)] (ZMod n)ˣ) := by
  classical
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨L, hFL, hNL, hGalL, ζ, α, ps, hζ, hps_ne, hαn, hadj, hfinL⟩ :=
    exists_tower_affine n k
  letI : Field L := hFL
  letI : NumberField L := hNL
  letI : IsGalois ℚ L := hGalL
  have hα_ne : ∀ i : Fin k, α i ≠ 0 := by
    intro i h0
    have h1 := hαn i
    rw [h0, zero_pow hn0] at h1
    exact hps_ne i ((algebraMap ℚ L).injective (by rw [map_zero]; exact h1.symm))
  -- For each `σ : L ≃ₐ[ℚ] L` and `i : Fin k`, extract the unique `c : ZMod n` with `σ (α i) = ζ^c.val * α i`.
  have hratio_exists : ∀ (σ : L ≃ₐ[ℚ] L) (i : Fin k),
      ∃ c : ZMod n, ζ ^ c.val * α i = σ (α i) := by
    intro σ i
    have hpow1 : (σ (α i) / α i) ^ n = 1 := by
      rw [div_pow, ← map_pow, hαn i, σ.commutes (ps i), div_self]
      intro h0
      exact hps_ne i ((algebraMap ℚ L).injective (by rw [map_zero]; exact h0))
    obtain ⟨m, hm_lt, hm_eq⟩ := hζ.eq_pow_of_pow_eq_one hpow1
    refine ⟨(m : ZMod n), ?_⟩
    rw [ZMod.val_natCast_of_lt hm_lt, hm_eq, div_mul_cancel₀ _ (hα_ne i)]
  have hratio_unique : ∀ (i : Fin k) (c₁ c₂ : ZMod n),
      ζ ^ c₁.val * α i = ζ ^ c₂.val * α i → c₁ = c₂ := by
    intro i c₁ c₂ h
    have hpow : ζ ^ c₁.val = ζ ^ c₂.val := mul_right_cancel₀ (hα_ne i) h
    exact ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt c₁) (ZMod.val_lt c₂) hpow)
  choose a ha using hratio_exists
  let u : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ := IsPrimitiveRoot.autToPow ℚ hζ
  have hu_spec : ∀ σ : L ≃ₐ[ℚ] L, ζ ^ ((u σ : ZMod n).val) = σ ζ :=
    IsPrimitiveRoot.autToPow_spec ℚ hζ
  let φ := zmodUnitsAction n (Fin k → Multiplicative (ZMod n))
    (pow_eq_one_pi_multiplicative_zmod n k)
  let Φ : (L ≃ₐ[ℚ] L) →* (Fin k → Multiplicative (ZMod n)) ⋊[φ] (ZMod n)ˣ :=
    { toFun := fun σ => ⟨fun i => Multiplicative.ofAdd (a σ i), u σ⟩
      map_one' := by
        apply SemidirectProduct.ext
        · funext i
          change Multiplicative.ofAdd (a 1 i) = 1
          have ha1 : a 1 i = 0 := hratio_unique i (a 1 i) 0 (by
            rw [ha 1 i, ZMod.val_zero, pow_zero, one_mul, AlgEquiv.one_apply])
          rw [ha1]
          rfl
        · exact map_one u
      map_mul' := fun σ τ => by
        apply SemidirectProduct.ext
        · funext i
          rw [SemidirectProduct.mul_left]
          change Multiplicative.ofAdd (a (σ * τ) i) =
            Multiplicative.ofAdd (a σ i) * (Multiplicative.ofAdd (a τ i)) ^ ((u σ : ZMod n).val)
          have hrhs : Multiplicative.ofAdd (a σ i) *
              (Multiplicative.ofAdd (a τ i)) ^ ((u σ : ZMod n).val) =
              Multiplicative.ofAdd (a σ i + ((u σ : ZMod n) * a τ i)) := by
            rw [← ofAdd_nsmul, ← ofAdd_add]
            congr 1
            rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
          rw [hrhs]
          congr 1
          apply hratio_unique i
          rw [ha (σ * τ) i, AlgEquiv.mul_apply, ← ha τ i, map_mul, map_pow, ← hu_spec σ, ← ha σ i]
          have hpow_eq : ζ ^ (a σ i + (u σ : ZMod n) * a τ i).val =
              (ζ ^ ((u σ : ZMod n).val)) ^ (a τ i).val * ζ ^ (a σ i).val := by
            have hmod : ∀ m : ℕ, ζ ^ (m % n) = ζ ^ m := fun m => by
              have hd := (Nat.div_add_mod m n).symm
              conv_rhs => rw [hd, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
            rw [ZMod.val_add, hmod, pow_add, ZMod.val_mul, hmod, pow_mul, mul_comm]
          rw [hpow_eq]
          ring
        · exact map_mul u σ τ }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hu1 : u σ = 1 := congrArg SemidirectProduct.right hσ
    have ha0 : ∀ i : Fin k, a σ i = 0 := fun i => by
      have hl := congrFun (congrArg SemidirectProduct.left hσ) i
      exact Multiplicative.ofAdd.injective hl
    have hfix_ζ : σ ζ = ζ := by
      rw [← hu_spec σ, hu1]
      by_cases hn1 : n = 1
      · subst hn1
        have hζ1 : ζ = 1 := by simpa using hζ.pow_eq_one
        simp [hζ1]
      · haveI : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)⟩
        rw [Units.val_one, ZMod.val_one, pow_one]
    have hfix_α : ∀ i : Fin k, σ (α i) = α i := fun i => by
      rw [← ha σ i, ha0 i, ZMod.val_zero, pow_zero, one_mul]
    have hadj_alg : Algebra.adjoin ℚ (insert ζ (Set.range α)) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
            (fun x _ => Algebra.IsAlgebraic.isAlgebraic x),
          hadj, IntermediateField.top_toSubalgebra]
    apply AlgEquiv.coe_toAlgHom_injective
    refine AlgHom.ext_of_adjoin_eq_top hadj_alg ?_
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, rfl⟩
    · exact hfix_ζ
    · exact hfix_α i
  have hcard_gal : Nat.card (L ≃ₐ[ℚ] L) = n ^ k * n.totient := by
    rw [IsGalois.card_aut_eq_finrank ℚ L, hfinL]
  haveI : Finite ((Fin k → Multiplicative (ZMod n)) ⋊[φ] (ZMod n)ˣ) :=
    Finite.of_equiv _ (semidirectEquivProd _ _ φ).symm
  have hcard_target :
      Nat.card ((Fin k → Multiplicative (ZMod n)) ⋊[φ] (ZMod n)ˣ) = n ^ k * n.totient := by
    rw [Nat.card_congr (semidirectEquivProd _ _ φ), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp [ZMod.card_units_eq_totient]
  have hΦ_bij : Function.Bijective Φ :=
    hΦ_inj.bijective_of_nat_card_le (by rw [hcard_gal, hcard_target])
  exact ⟨⟨{
    L := L
    to_field := inferInstance
    to_algebra := inferInstance
    to_isGalois := inferInstance
    iso := (MulEquiv.ofBijective Φ hΦ_bij).symm
  }⟩⟩

/-! ## Section 4: Arbitrary finite abelian groups `A` of exponent dividing `n` -/

/-- For every positive integer `n` and every finite abelian group `A` (in any universe) of
exponent dividing `n`, the scalar semidirect product `A ⋊[zmodUnitsAction n A hexp] (ZMod n)ˣ`
is realizable as a Galois group over `ℚ`. -/
theorem isRealizable_scalar_semidirect {A : Type u} [CommGroup A] [Finite A]
    (n : ℕ) [NeZero n] (hexp : ∀ a : A, a ^ n = 1) :
    IsRealizable ℚ (A ⋊[zmodUnitsAction n A hexp] (ZMod n)ˣ) := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  let k : ℕ := Fintype.card A
  let eA : A ≃ Fin k := Fintype.equivFin A
  -- Build a `(ZMod n)ˣ`-equivariant surjection `π : (Fin k → Multiplicative (ZMod n)) →* A`.
  let π : (Fin k → Multiplicative (ZMod n)) →* A :=
    { toFun := fun f => ∏ i : Fin k, (eA.symm i) ^ (Multiplicative.toAdd (f i)).val
      map_one' := by
        simp [Finset.prod_eq_one]
      map_mul' := fun f g => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.mul_apply, toAdd_mul, ZMod.val_add, pow_eq_pow_mod_of_pow_eq_one hexp, pow_add] }
  have hπ_surj : Function.Surjective π := by
    intro a
    by_cases hn1 : n = 1
    · subst hn1
      have ha1 : a = 1 := by simpa using hexp a
      exact ⟨1, by rw [map_one, ha1]⟩
    · haveI : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)⟩
      let i₀ : Fin k := eA a
      refine ⟨fun i => if i = i₀ then Multiplicative.ofAdd (1 : ZMod n) else 1, ?_⟩
      change ∏ i : Fin k, (eA.symm i) ^ (Multiplicative.toAdd
        (if i = i₀ then Multiplicative.ofAdd (1 : ZMod n) else 1)).val = a
      rw [Finset.prod_eq_single i₀]
      · simp [i₀, ZMod.val_one]
      · intro i _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
  have hπ_equiv : ∀ (u : (ZMod n)ˣ) (f : Fin k → Multiplicative (ZMod n)),
      π (zmodUnitsAction n _ (pow_eq_one_pi_multiplicative_zmod n k) u f) =
        zmodUnitsAction n A hexp u (π f) := by
    intro u f
    change (∏ i : Fin k, (eA.symm i) ^ (Multiplicative.toAdd ((f i) ^ (u : ZMod n).val)).val) =
      (∏ i : Fin k, (eA.symm i) ^ (Multiplicative.toAdd (f i)).val) ^ (u : ZMod n).val
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.val_mul,
      pow_eq_pow_mod_of_pow_eq_one hexp, ← pow_mul, mul_comm]
  let Ψ : ((Fin k → Multiplicative (ZMod n)) ⋊[zmodUnitsAction n
        (Fin k → Multiplicative (ZMod n)) (pow_eq_one_pi_multiplicative_zmod n k)] (ZMod n)ˣ) →*
      (A ⋊[zmodUnitsAction n A hexp] (ZMod n)ˣ) :=
    { toFun := fun x => ⟨π x.left, x.right⟩
      map_one' := SemidirectProduct.ext (map_one π) rfl
      map_mul' := fun x y => by
        apply SemidirectProduct.ext
        · change π (x.left * zmodUnitsAction n _ _ x.right y.left) =
            π x.left * zmodUnitsAction n A hexp x.right (π y.left)
          rw [map_mul, hπ_equiv]
        · rfl }
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨a, u⟩
    obtain ⟨f, rfl⟩ := hπ_surj a
    exact ⟨⟨f, u⟩, rfl⟩
  haveI : Finite ((Fin k → Multiplicative (ZMod n)) ⋊[zmodUnitsAction n
      (Fin k → Multiplicative (ZMod n)) (pow_eq_one_pi_multiplicative_zmod n k)] (ZMod n)ˣ) :=
    Finite.of_equiv _ (semidirectEquivProd _ _ _).symm
  exact isRealizable_of_surjective Ψ hΨ_surj (isRealizable_pi_affine n k)

/-! ## Section 5: Affine groups `AGL₁(ℤ/nℤ)` and holomorphs of finite cyclic groups -/

/-- For every positive integer `n`, the affine group `Multiplicative (ZMod n) ⋊ (ZMod n)ˣ`
(in particular every prime Frobenius group `F_{p(p-1)} = C_p ⋊ C_{p-1}`) is realizable as a
Galois group over `ℚ`. -/
theorem isRealizable_affine_zmod (n : ℕ) [NeZero n] :
    IsRealizable ℚ (Multiplicative (ZMod n) ⋊[affineAction n] (ZMod n)ˣ) :=
  isRealizable_scalar_semidirect n (pow_eq_one_multiplicative_zmod n)

/-- Every automorphism of `Multiplicative (ZMod n)` comes from scalar multiplication by a unique
unit in `(ZMod n)ˣ`. -/
private noncomputable def zmodUnitsEquivMulAut (n : ℕ) [NeZero n] :
    (ZMod n)ˣ ≃* MulAut (Multiplicative (ZMod n)) := by
  refine MulEquiv.ofBijective (affineAction n) ⟨?_, ?_⟩
  · -- Injectivity: evaluate at `ofAdd 1`.
    intro u v huv
    have h1 := congrArg (fun φ : MulAut (Multiplicative (ZMod n)) =>
      φ (Multiplicative.ofAdd (1 : ZMod n))) huv
    simp only [affineAction, zmodUnitsAction_apply] at h1
    have h2 : ((u : ZMod n).val : ZMod n) = ((v : ZMod n).val : ZMod n) := by
      have := Multiplicative.ofAdd.injective (by
        simpa only [← ofAdd_nsmul, nsmul_eq_mul, mul_one] using h1)
      exact this
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h2
    exact Units.ext h2
  · -- Surjectivity: read off the image of `ofAdd 1` and its inverse.
    intro φ
    let a : ZMod n := Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod n)))
    let b : ZMod n := Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd (1 : ZMod n)))
    have hφ_apply : ∀ x : ZMod n,
        φ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (a * x) := by
      intro x
      have hx : Multiplicative.ofAdd x = (Multiplicative.ofAdd (1 : ZMod n)) ^ x.val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hx, map_pow]
      have ha : φ (Multiplicative.ofAdd (1 : ZMod n)) = Multiplicative.ofAdd a := rfl
      rw [ha, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    have hsymm_apply : ∀ x : ZMod n,
        φ.symm (Multiplicative.ofAdd x) = Multiplicative.ofAdd (b * x) := by
      intro x
      have hx : Multiplicative.ofAdd x = (Multiplicative.ofAdd (1 : ZMod n)) ^ x.val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hx, map_pow]
      have hb : φ.symm (Multiplicative.ofAdd (1 : ZMod n)) = Multiplicative.ofAdd b := rfl
      rw [hb, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    have hab : a * b = 1 := by
      have h := φ.apply_symm_apply (Multiplicative.ofAdd (1 : ZMod n))
      rw [hsymm_apply 1, hφ_apply (b * 1)] at h
      have h' := Multiplicative.ofAdd.injective h
      simpa [mul_one] using h'
    have hba : b * a = 1 := by rw [mul_comm]; exact hab
    let u : (ZMod n)ˣ := ⟨a, b, hab, hba⟩
    refine ⟨u, ?_⟩
    refine MulEquiv.ext fun x => ?_
    change (Multiplicative.ofAdd (Multiplicative.toAdd x)) ^ (u : ZMod n).val = φ x
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
    conv_rhs => rw [hx, hφ_apply]

/-- Every finite cyclic group `G` of cardinality `n` is isomorphic to `Multiplicative (ZMod n)`. -/
private noncomputable def mulEquivMultiplicativeZModOfIsCyclic {G : Type u} [Group G]
    [IsCyclic G] [Finite G] :
    Multiplicative (ZMod (Nat.card G)) ≃* G := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  let n : ℕ := Nat.card G
  haveI : NeZero n := ⟨Nat.card_pos.ne'⟩
  let g : G := (IsCyclic.exists_generator (α := G)).choose
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g := (IsCyclic.exists_generator (α := G)).choose_spec
  have hord : orderOf g = n := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    rw [← Nat.card_zpowers, htop, Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv]
  have hg_pow : g ^ n = 1 := hord ▸ pow_orderOf_eq_one g
  have hmod : ∀ m : ℕ, g ^ (m % n) = g ^ m := fun m => by
    have hd := (Nat.div_add_mod m n).symm
    conv_rhs => rw [hd, pow_add, pow_mul, hg_pow, one_pow, one_mul]
  let f : Multiplicative (ZMod n) →* G :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by
        change g ^ (0 : ZMod n).val = 1
        rw [ZMod.val_zero, pow_zero]
      map_mul' := fun x y => by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, hmod, pow_add] }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hmodEq : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD n] := by
      have h := pow_eq_pow_iff_modEq.mp hxy
      rwa [hord] at h
    have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val :=
      Nat.ModEq.eq_of_lt_of_lt hmodEq (ZMod.val_lt (Multiplicative.toAdd x))
        (ZMod.val_lt (Multiplicative.toAdd y))
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hval)
  have hcard : Nat.card (Multiplicative (ZMod n)) = Nat.card G := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card n]
  exact MulEquiv.ofBijective f (hf_inj.bijective_of_nat_card_le hcard.ge)

/-- The holomorph `G ⋊[MonoidHom.id (MulAut G)] MulAut G` of every finite cyclic group `G`
(in any universe) is realizable as a Galois group over `ℚ`. -/
theorem isRealizable_holomorph_of_isCyclic {G : Type u} [Group G] [IsCyclic G] [Finite G] :
    IsRealizable ℚ (G ⋊[MonoidHom.id (MulAut G)] MulAut G) := by
  let n : ℕ := Nat.card G
  haveI : NeZero n := ⟨Nat.card_pos.ne'⟩
  let e : Multiplicative (ZMod n) ≃* G := mulEquivMultiplicativeZModOfIsCyclic
  let eAut : (ZMod n)ˣ ≃* MulAut G :=
    (zmodUnitsEquivMulAut n).trans
      { toFun := fun φ => e.symm.trans (φ.trans e)
        invFun := fun ψ => e.trans (ψ.trans e.symm)
        left_inv := fun φ => by ext x; simp
        right_inv := fun ψ => by ext x; simp
        map_mul' := fun φ₁ φ₂ => by ext x; simp }
  have hcompat : ∀ (u : (ZMod n)ˣ) (x : Multiplicative (ZMod n)),
      e (affineAction n u x) = eAut u (e x) := by
    intro u x
    change e (affineAction n u x) = e ((zmodUnitsEquivMulAut n u) (e.symm (e x)))
    rw [e.symm_apply_apply]
    rfl
  let eHol : (Multiplicative (ZMod n) ⋊[affineAction n] (ZMod n)ˣ) ≃*
      (G ⋊[MonoidHom.id (MulAut G)] MulAut G) :=
    { toFun := fun p => ⟨e p.left, eAut p.right⟩
      invFun := fun q => ⟨e.symm q.left, eAut.symm q.right⟩
      left_inv := fun ⟨x, u⟩ => SemidirectProduct.ext (e.symm_apply_apply x) (eAut.symm_apply_apply u)
      right_inv := fun ⟨x, ψ⟩ => SemidirectProduct.ext (e.apply_symm_apply x) (eAut.apply_symm_apply ψ)
      map_mul' := fun p q => by
        apply SemidirectProduct.ext
        · change e (p.left * affineAction n p.right q.left) = e p.left * (eAut p.right) (e q.left)
          rw [map_mul, hcompat]
        · exact map_mul eAut p.right q.right }
  exact isRealizable_of_mulEquiv eHol (isRealizable_affine_zmod n)

/-! ## Section 6: Generalized dihedral groups and `DihedralGroup 6` -/

/-- The inversion action of `Multiplicative (ZMod 2)` on an abelian group `A`, sending the
nontrivial element to `a ↦ a⁻¹`. -/
def inversionAction (A : Type u) [CommGroup A] : Multiplicative (ZMod 2) →* MulAut A where
  toFun s :=
    if Multiplicative.toAdd s = 0 then MulEquiv.refl A
    else
      { toFun := fun a => a⁻¹
        invFun := fun a => a⁻¹
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := fun a b => mul_inv_rev a b |>.trans (mul_comm _ _) }
  map_one' := by
    change (if (0 : ZMod 2) = 0 then _ else _) = 1
    simp [MulEquiv.refl]
    rfl
  map_mul' s t := by
    have hs : Multiplicative.toAdd s = 0 ∨ Multiplicative.toAdd s = 1 := by
      fin_cases s <;> decide
    have ht : Multiplicative.toAdd t = 0 ∨ Multiplicative.toAdd t = 1 := by
      fin_cases t <;> decide
    ext a
    rcases hs with hs0 | hs1 <;> rcases ht with ht0 | ht1
    · have hst : Multiplicative.toAdd (s * t) = 0 := by rw [toAdd_mul, hs0, ht0]; decide
      simp [hs0, ht0, hst]
    · have hst : Multiplicative.toAdd (s * t) = 1 := by rw [toAdd_mul, hs0, ht1]; decide
      simp [hs0, ht1, hst]
    · have hst : Multiplicative.toAdd (s * t) = 1 := by rw [toAdd_mul, hs1, ht0]; decide
      simp [hs1, ht0, hst]
    · have hst : Multiplicative.toAdd (s * t) = 0 := by rw [toAdd_mul, hs1, ht1]; decide
      simp [hs1, ht1, hst]

@[simp]
theorem inversionAction_one {A : Type u} [CommGroup A] (a : A) :
    inversionAction A 1 a = a := by
  rw [map_one, MulAut.one_apply]

@[simp]
theorem inversionAction_ofAdd_one {A : Type u} [CommGroup A] (a : A) :
    inversionAction A (Multiplicative.ofAdd (1 : ZMod 2)) a = a⁻¹ := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [inversionAction, h1]

/-- When `n` satisfies `φ(n) = 2` (specifically `n = 4` or `n = 6`), `(ZMod n)ˣ` is isomorphic
to `Multiplicative (ZMod 2)` and acts by inversion on any abelian group of exponent dividing `n`. -/
private theorem isRealizable_generalizedDihedral_of_units_two {A : Type u} [CommGroup A] [Finite A]
    (n : ℕ) [NeZero n] (hexp : ∀ a : A, a ^ n = 1)
    (eU : (ZMod n)ˣ ≃* Multiplicative (ZMod 2))
    (hact : ∀ (u : (ZMod n)ˣ) (a : A),
      zmodUnitsAction n A hexp u a = inversionAction A (eU u) a) :
    IsRealizable ℚ (A ⋊[inversionAction A] Multiplicative (ZMod 2)) := by
  let eSD : (A ⋊[zmodUnitsAction n A hexp] (ZMod n)ˣ) ≃*
      (A ⋊[inversionAction A] Multiplicative (ZMod 2)) :=
    { toFun := fun p => ⟨p.left, eU p.right⟩
      invFun := fun q => ⟨q.left, eU.symm q.right⟩
      left_inv := fun ⟨a, u⟩ => SemidirectProduct.ext rfl (eU.symm_apply_apply u)
      right_inv := fun ⟨a, s⟩ => SemidirectProduct.ext rfl (eU.apply_symm_apply s)
      map_mul' := fun p q => by
        apply SemidirectProduct.ext
        · change p.left * zmodUnitsAction n A hexp p.right q.left =
            p.left * inversionAction A (eU p.right) q.left
          rw [hact]
        · exact map_mul eU p.right q.right }
  exact isRealizable_of_mulEquiv eSD (isRealizable_scalar_semidirect n hexp)

/-- For every finite abelian group `A` (in any universe) of exponent dividing `4`,
the generalized dihedral group `A ⋊[inversionAction A] Multiplicative (ZMod 2)` is realizable
as a Galois group over `ℚ`. -/
theorem isRealizable_generalizedDihedral_of_pow_four {A : Type u} [CommGroup A] [Finite A]
    (h4 : ∀ a : A, a ^ 4 = 1) :
    IsRealizable ℚ (A ⋊[inversionAction A] Multiplicative (ZMod 2)) := by
  let eU : (ZMod 4)ˣ ≃* Multiplicative (ZMod 2) :=
    { toFun := fun u => if u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun s => if Multiplicative.toAdd s = 0 then 1 else -1
      left_inv := by decide
      right_inv := by decide
      map_mul' := by decide }
  refine isRealizable_generalizedDihedral_of_units_two 4 h4 eU ?_
  intro u a
  have hu : u = 1 ∨ u = -1 := by revert u; decide
  rcases hu with rfl | rfl
  · rw [map_one, map_one, map_one, MulAut.one_apply]
  · have hval : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := by decide
    have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
    have hinv : a ^ 3 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h4 a)
    rw [zmodUnitsAction_apply, hval, hinv]
    simp [inversionAction, eU, hne]

/-- For every finite abelian group `A` (in any universe) of exponent dividing `6`,
the generalized dihedral group `A ⋊[inversionAction A] Multiplicative (ZMod 2)` is realizable
as a Galois group over `ℚ`. -/
theorem isRealizable_generalizedDihedral_of_pow_six {A : Type u} [CommGroup A] [Finite A]
    (h6 : ∀ a : A, a ^ 6 = 1) :
    IsRealizable ℚ (A ⋊[inversionAction A] Multiplicative (ZMod 2)) := by
  let eU : (ZMod 6)ˣ ≃* Multiplicative (ZMod 2) :=
    { toFun := fun u => if u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun s => if Multiplicative.toAdd s = 0 then 1 else -1
      left_inv := by decide
      right_inv := by decide
      map_mul' := by decide }
  refine isRealizable_generalizedDihedral_of_units_two 6 h6 eU ?_
  intro u a
  have hu : u = 1 ∨ u = -1 := by revert u; decide
  rcases hu with rfl | rfl
  · rw [map_one, map_one, map_one, MulAut.one_apply]
  · have hval : ((-1 : (ZMod 6)ˣ) : ZMod 6).val = 5 := by decide
    have hne : (-1 : (ZMod 6)ˣ) ≠ 1 := by decide
    have hinv : a ^ 5 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h6 a)
    rw [zmodUnitsAction_apply, hval, hinv]
    simp [inversionAction, eU, hne]

/-- `DihedralGroup n` is isomorphic to `Multiplicative (ZMod n) ⋊[inversionAction _] Multiplicative (ZMod 2)`. -/
private def dihedralEquivInversionSemidirect (n : ℕ) :
    (Multiplicative (ZMod n) ⋊[inversionAction (Multiplicative (ZMod n))] Multiplicative (ZMod 2)) ≃*
      DihedralGroup n where
  toFun p :=
    if Multiplicative.toAdd p.right = 0 then DihedralGroup.r (Multiplicative.toAdd p.left)
    else DihedralGroup.sr (-(Multiplicative.toAdd p.left))
  invFun x :=
    match x with
    | .r i => ⟨Multiplicative.ofAdd i, 1⟩
    | .sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd (1 : ZMod 2)⟩
  left_inv p := by
    rcases p with ⟨a, s⟩
    have hs : Multiplicative.toAdd s = 0 ∨ Multiplicative.toAdd s = 1 := by
      fin_cases s <;> decide
    rcases hs with hs0 | hs1
    · have hs' : s = 1 := Multiplicative.toAdd.injective hs0
      simp [hs']
    · have hs' : s = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective hs1
      simp [hs']
  right_inv x := by
    cases x with
    | r i => simp
    | sr i =>
      have h1 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h1]
  map_mul' p q := by
    rcases p with ⟨a, s⟩
    rcases q with ⟨b, t⟩
    have hs : Multiplicative.toAdd s = 0 ∨ Multiplicative.toAdd s = 1 := by
      fin_cases s <;> decide
    have ht : Multiplicative.toAdd t = 0 ∨ Multiplicative.toAdd t = 1 := by
      fin_cases t <;> decide
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    change (if Multiplicative.toAdd (s * t) = 0 then
        DihedralGroup.r (Multiplicative.toAdd (a * inversionAction _ s b))
      else DihedralGroup.sr (-(Multiplicative.toAdd (a * inversionAction _ s b)))) =
      (if Multiplicative.toAdd s = 0 then DihedralGroup.r (Multiplicative.toAdd a)
        else DihedralGroup.sr (-(Multiplicative.toAdd a))) *
      (if Multiplicative.toAdd t = 0 then DihedralGroup.r (Multiplicative.toAdd b)
        else DihedralGroup.sr (-(Multiplicative.toAdd b)))
    rcases hs with hs0 | hs1 <;> rcases ht with ht0 | ht1
    · have hs' : s = 1 := Multiplicative.toAdd.injective hs0
      have hst : Multiplicative.toAdd (s * t) = 0 := by rw [toAdd_mul, hs0, ht0]; decide
      have hact : inversionAction (Multiplicative (ZMod n)) s b = b := by
        rw [hs', map_one, MulAut.one_apply]
      rw [ite_eq_left_iff.mpr (fun h => absurd hst h),
        ite_eq_left_iff.mpr (fun h => absurd hs0 h),
        ite_eq_left_iff.mpr (fun h => absurd ht0 h), hact, toAdd_mul, DihedralGroup.r_mul_r]
    · have hs' : s = 1 := Multiplicative.toAdd.injective hs0
      have hst : Multiplicative.toAdd (s * t) = 1 := by rw [toAdd_mul, hs0, ht1]; decide
      have hact : inversionAction (Multiplicative (ZMod n)) s b = b := by
        rw [hs', map_one, MulAut.one_apply]
      rw [ite_eq_right_iff.mpr (fun h => absurd (hst.symm.trans h) h1),
        ite_eq_left_iff.mpr (fun h => absurd hs0 h),
        ite_eq_right_iff.mpr (fun h => absurd (ht1.symm.trans h) h1),
        hact, toAdd_mul, DihedralGroup.r_mul_sr]
      congr 1
      ring
    · have hst : Multiplicative.toAdd (s * t) = 1 := by rw [toAdd_mul, hs1, ht0]; decide
      have hsne : s ≠ 1 := fun h => h1 (hs1.symm.trans (by rw [h]; rfl))
      have hact : inversionAction (Multiplicative (ZMod n)) s b = b⁻¹ := by
        simp [inversionAction, hsne]
      rw [ite_eq_right_iff.mpr (fun h => absurd (hst.symm.trans h) h1),
        ite_eq_right_iff.mpr (fun h => absurd (hs1.symm.trans h) h1),
        ite_eq_left_iff.mpr (fun h => absurd ht0 h),
        hact, toAdd_mul, toAdd_inv, DihedralGroup.sr_mul_r]
      congr 1
      ring
    · have hst : Multiplicative.toAdd (s * t) = 0 := by rw [toAdd_mul, hs1, ht1]; decide
      have hsne : s ≠ 1 := fun h => h1 (hs1.symm.trans (by rw [h]; rfl))
      have hact : inversionAction (Multiplicative (ZMod n)) s b = b⁻¹ := by
        simp [inversionAction, hsne]
      rw [ite_eq_left_iff.mpr (fun h => absurd hst h),
        ite_eq_right_iff.mpr (fun h => absurd (hs1.symm.trans h) h1),
        ite_eq_right_iff.mpr (fun h => absurd (ht1.symm.trans h) h1),
        hact, toAdd_mul, toAdd_inv, DihedralGroup.sr_mul_sr]
      congr 1
      ring

/-- The dihedral group `DihedralGroup 6` of order `12` is realizable as a Galois group over `ℚ`. -/
theorem isRealizable_dihedralGroup_six : IsRealizable ℚ (DihedralGroup 6) :=
  isRealizable_of_mulEquiv (dihedralEquivInversionSemidirect 6)
    (isRealizable_generalizedDihedral_of_pow_six (pow_eq_one_multiplicative_zmod 6))

/-! ## Section 7: Direct products with arbitrary finite abelian groups -/

/-- Every direct product `(A ⋊ (ZMod n)ˣ) × B` of a scalar semidirect product and an arbitrary
finite abelian group `B` is realizable as a Galois group over `ℚ`. -/
theorem isRealizable_scalar_semidirect_prod_commGroup {A : Type u} {B : Type v}
    [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (n : ℕ) [NeZero n] (hexp : ∀ a : A, a ^ n = 1) :
    IsRealizable ℚ ((A ⋊[zmodUnitsAction n A hexp] (ZMod n)ˣ) × B) := by
  haveI : Finite (A ⋊[zmodUnitsAction n A hexp] (ZMod n)ˣ) :=
    Finite.of_equiv _ (semidirectEquivProd A (ZMod n)ˣ (zmodUnitsAction n A hexp)).symm
  exact isRealizable_prod_of_commGroup (isRealizable_scalar_semidirect n hexp)

/-- Every direct product `(G ⋊ MulAut G) × B` of the holomorph of a finite cyclic group `G`
and an arbitrary finite abelian group `B` is realizable as a Galois group over `ℚ`. -/
theorem isRealizable_holomorph_of_isCyclic_prod_commGroup {G : Type u} {B : Type v}
    [Group G] [IsCyclic G] [Finite G] [CommGroup B] [Finite B] :
    IsRealizable ℚ ((G ⋊[MonoidHom.id (MulAut G)] MulAut G) × B) := by
  haveI : Finite (MulAut G) :=
    Finite.of_injective (fun f : MulAut G => (f : G → G)) fun f g h => MulEquiv.ext (congrFun h)
  haveI : Finite (G ⋊[MonoidHom.id (MulAut G)] MulAut G) :=
    Finite.of_equiv _ (semidirectEquivProd G (MulAut G) (MonoidHom.id (MulAut G))).symm
  exact isRealizable_prod_of_commGroup isRealizable_holomorph_of_isCyclic

end InverseGalois
