import AnalyticNumberTheory.ExponentialSums.QuadraticClassPolynomials

/-! # Descent of quadratic cyclotomic factors to integer polynomials

Separating the three possible coefficients of a lifted factor leaves a
linear combination of the two Gaussian periods. For p ≡ 1 mod 4 this gives
the two conjugate factors (Y ± √p Z)/2 with integral Y and Z.
-/

noncomputable section

open Finset Polynomial
open scoped Polynomial

namespace AnalyticNumberTheory.ExponentialSums

variable {p : ℕ} [Fact p.Prime]

/-- Multiplication by a nonzero residue permutes sums over quadratic classes by its sign. -/
theorem sum_mul_legendreClass {A : Type*} [AddCommMonoid A] (u : (ZMod p)ˣ) (ε : ℤ) (f : ZMod p → A) :
    (∑ a ∈ legendreClass p ε, f ((u : ZMod p)*a)) =
      ∑ b ∈ legendreClass p (quadraticChar (ZMod p) u * ε), f b := by
  apply Multiplicative.ofAdd.injective
  simpa only [ofAdd_sum] using prod_mul_legendreClass u ε (fun a => Multiplicative.ofAdd (f a))

/-- The three integral coefficient polynomials of one lift give all its complex specializations. -/
theorem quadraticClassPolynomial_eq_periods (v u : (ZMod p)ˣ) (hv : quadraticChar (ZMod p) v = -1) :
    let F := quadraticClassLift p 1
    let B (x : ZMod p) := (F.coeff x).map (Int.castRingHom ℂ)
    let e := quadraticChar (ZMod p) u
    quadraticClassPolynomial p e = B 0 + B 1 * C (quadraticPeriod p e) +
      B v * C (quadraticPeriod p (-e)) := by
  intro F B e
  have hpart {r : ZMod p} (hr : r ≠ 0) (ε : ℤ) (hrε : quadraticChar (ZMod p) r = ε) :
      (∑ a ∈ legendreClass p ε, B a * C (ZMod.stdAddChar ((u : ZMod p)*a))) =
        B r * C (quadraticPeriod p (e*ε)) := by
    have hε : ε ≠ 0 := hrε ▸ quadraticChar_eq_zero_iff.not.mpr hr
    calc
      _ = ∑ a ∈ legendreClass p ε, B r * C (ZMod.stdAddChar ((u : ZMod p)*a)) := by
        apply sum_congr rfl
        intro a ha
        have hsign := (mem_filter.mp ha).2
        have ha₀ : a ≠ 0 := quadraticChar_eq_zero_iff.not.mp (hsign ▸ hε)
        have he := coeff_quadraticClassLift_eq_of_sign 1 ha₀ hr (hsign.trans hrε.symm)
        change ((quadraticClassLift p 1).coeff a).map _ * _ = ((quadraticClassLift p 1).coeff r).map _ * _
        rw [he]
      _ = B r * C (∑ a ∈ legendreClass p ε, ZMod.stdAddChar ((u : ZMod p)*a)) := by rw [map_sum, mul_sum]
      _ = _ := by rw [sum_mul_legendreClass u ε ZMod.stdAddChar]; rfl
  have h := quadraticClassPolynomial_eq_sum_coeff u 1
  rw [mul_one] at h
  change quadraticClassPolynomial p e = ∑ a : ZMod p, B a * C (ZMod.stdAddChar ((u : ZMod p)*a)) at h
  rw [h, sum_eq_zero_add_legendreClasses, hpart one_ne_zero 1 (map_one _), hpart v.ne_zero (-1) hv]
  simp only [mul_zero, AddChar.map_zero_eq_one, map_one, mul_one, mul_neg]

/-- Twice the two conjugate factors are Y − √p Z and Y + √p Z for integer polynomials Y and Z. -/
theorem exists_int_quadraticClassPolynomials (hp : p % 4 = 1) :
    ∃ Y Z : ℤ[X],
      2 * quadraticClassPolynomial p 1 = Y.map (Int.castRingHom ℂ) -
        C (Real.sqrt p : ℂ) * Z.map (Int.castRingHom ℂ) ∧
      2 * quadraticClassPolynomial p (-1) = Y.map (Int.castRingHom ℂ) +
        C (Real.sqrt p : ℂ) * Z.map (Int.castRingHom ℂ) := by
  have hp₂ : p ≠ 2 := by omega
  obtain ⟨v,hv⟩ := quadraticChar_exists_neg_one' (F := ZMod p)
    (by simpa only [ZMod.ringChar_zmod_n] using hp₂)
  let F := quadraticClassLift p 1
  let a := F.coeff 0
  let b := F.coeff 1
  let d := F.coeff v
  let φ := Polynomial.mapRingHom (Int.castRingHom ℂ)
  have hR : quadraticClassPolynomial p 1 =
      φ a + φ b * C (quadraticPeriod p 1) + φ d * C (quadraticPeriod p (-1)) := by
    simpa only [φ, Polynomial.coe_mapRingHom, a, b, d, F, Units.val_one, map_one] using quadraticClassPolynomial_eq_periods v 1 hv
  have hN : quadraticClassPolynomial p (-1) =
      φ a + φ b * C (quadraticPeriod p (-1)) + φ d * C (quadraticPeriod p 1) := by
    simpa only [φ, Polynomial.coe_mapRingHom, a, b, d, F, hv, neg_neg] using quadraticClassPolynomial_eq_periods v v hv
  obtain ⟨hr,hn⟩ := quadraticPeriod_values hp₂
  rw [ite_eq_left hp, one_mul] at hr hn
  have hr' : (2 : ℂ[X])*C (quadraticPeriod p 1) = -1 + C (Real.sqrt p : ℂ) := by
    have e : 2*quadraticPeriod p 1 = -1 + (Real.sqrt p : ℂ) := by rw [hr]; ring
    simpa [Polynomial.C_ofNat] using congrArg (C : ℂ →+* ℂ[X]) e
  have hn' : (2 : ℂ[X])*C (quadraticPeriod p (-1)) = -1 - C (Real.sqrt p : ℂ) := by
    have e : 2*quadraticPeriod p (-1) = -1 - (Real.sqrt p : ℂ) := by rw [hn]; ring
    simpa [Polynomial.C_ofNat] using congrArg (C : ℂ →+* ℂ[X]) e
  refine ⟨2*a-b-d, d-b, ?_⟩
  change 2*quadraticClassPolynomial p 1 = φ (2*a-b-d) - C (Real.sqrt p : ℂ)*φ (d-b) ∧
    2*quadraticClassPolynomial p (-1) = φ (2*a-b-d) + C (Real.sqrt p : ℂ)*φ (d-b)
  rw [hR, hN]
  simp only [map_sub, map_mul, map_ofNat]
  constructor
  · linear_combination (φ b)*hr' + (φ d)*hn'
  · linear_combination (φ b)*hn' + (φ d)*hr'

end AnalyticNumberTheory.ExponentialSums
