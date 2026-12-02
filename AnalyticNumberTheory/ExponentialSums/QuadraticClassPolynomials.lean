import AnalyticNumberTheory.ExponentialSums.QuadraticPeriods
import AnalyticNumberTheory.AnalyticTools.FiniteFourierSpecialization

/-! # Cyclotomic factors over quadratic residue classes

Before substituting the standard p-th root of unity, keep the products in
the group algebra of the residue field over the integer polynomial ring.
The coefficient at an exponent is constant on each of the two nonzero
quadratic classes.
-/

noncomputable section

open Finset Polynomial
open AnalyticNumberTheory.AnalyticTools
open scoped Polynomial

namespace AnalyticNumberTheory.ExponentialSums

variable {p : ℕ} [Fact p.Prime]

/-- The complex polynomial whose roots have exponents in a prescribed quadratic class. -/
def quadraticClassPolynomial (p : ℕ) [Fact p.Prime] (ε : ℤ) : ℂ[X] :=
  ∏ a ∈ legendreClass p ε, (X - C (ZMod.stdAddChar a))

/-- Lift the same factor to the group algebra, retaining integer polynomials at every exponent. -/
def quadraticClassLift (p : ℕ) [Fact p.Prime] (ε : ℤ) : AddMonoidAlgebra ℤ[X] (ZMod p) :=
  ∏ a ∈ legendreClass p ε, (AddMonoidAlgebra.single 0 X - AddMonoidAlgebra.single a 1)

private theorem domCongr_quadraticClassLift (u : (ZMod p)ˣ) (ε : ℤ) :
    AddMonoidAlgebra.domCongr ℤ ℤ[X] (DistribMulAction.toAddEquiv (ZMod p) u) (quadraticClassLift p ε) =
      quadraticClassLift p (quadraticChar (ZMod p) u * ε) := by
  simp only [quadraticClassLift, map_prod, map_sub, AddMonoidAlgebra.domCongr_single, map_zero]
  exact prod_mul_legendreClass u ε (fun b => AddMonoidAlgebra.single 0 X - AddMonoidAlgebra.single b 1)

/-- The coefficient at a multiplied exponent moves to the class twisted by the same unit. -/
theorem coeff_quadraticClassLift_mul (u : (ZMod p)ˣ) (ε : ℤ) (a : ZMod p) :
    (quadraticClassLift p (quadraticChar (ZMod p) u * ε)).coeff ((u : ZMod p)*a) =
      (quadraticClassLift p ε).coeff a := by
  rw [← domCongr_quadraticClassLift u ε, AddMonoidAlgebra.coeff_domCongr]
  exact congrArg (quadraticClassLift p ε).coeff ((DistribMulAction.toAddEquiv (ZMod p) u).symm_apply_apply a)

/-- The lifted polynomial has equal coefficients at nonzero exponents of the same quadratic sign. -/
theorem coeff_quadraticClassLift_eq_of_sign (ε : ℤ) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : quadraticChar (ZMod p) a = quadraticChar (ZMod p) b) :
    (quadraticClassLift p ε).coeff a = (quadraticClassLift p ε).coeff b := by
  let u := Units.mk0 (b/a) (div_ne_zero hb ha)
  have hu : (u : ZMod p)*a = b := div_mul_cancel₀ b ha
  have hc : quadraticChar (ZMod p) u = 1 := by
    apply mul_right_cancel₀ (quadraticChar_eq_zero_iff.not.mpr ha)
    rw [one_mul, ← map_mul, hu, hab]
  simpa only [hu, hc, one_mul] using (coeff_quadraticClassLift_mul u ε a).symm

/-- A complex class polynomial is the finite Fourier evaluation of the integer-coefficient lift. -/
theorem quadraticClassPolynomial_eq_sum_coeff (u : (ZMod p)ˣ) (ε : ℤ) :
    quadraticClassPolynomial p (quadraticChar (ZMod p) u * ε) =
      ∑ a : ZMod p, ((quadraticClassLift p ε).coeff a).map (Int.castRingHom ℂ) *
        C (ZMod.stdAddChar ((u : ZMod p)*a)) := by
  let φ := Polynomial.mapRingHom (Int.castRingHom ℂ)
  let ψ : AddChar (ZMod p) ℂ[X] := (Polynomial.C : ℂ →+* ℂ[X]).toMonoidHom.compAddChar
    (ZMod.stdAddChar.mulShift (u : ZMod p))
  calc
    _ = ∏ a ∈ legendreClass p ε, (X - C (ZMod.stdAddChar ((u : ZMod p)*a))) :=
      (prod_mul_legendreClass u ε (fun a => X - C (ZMod.stdAddChar a))).symm
    _ = finiteFourierEval φ ψ (quadraticClassLift p ε) := by
      rw [quadraticClassLift, finiteFourierEval_prod_sub]
      simp [φ, ψ]
    _ = _ := finiteFourierEval_eq_sum φ ψ _

end AnalyticNumberTheory.ExponentialSums
