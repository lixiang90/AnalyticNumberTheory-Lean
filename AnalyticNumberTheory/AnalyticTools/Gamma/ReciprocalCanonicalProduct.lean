import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassMultiplicity
import AnalyticNumberTheory.AnalyticTools.Gamma.Basic

/-! # Reciprocal Gamma as a canonical product of degree one -/

noncomputable section
open Complex
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The nonzero poles of Gamma, starting with minus one. -/
def negativePole (n : ℕ) : ℂ := -((n:ℂ)+1)

/-- The negative integers satisfy the majorant condition with constant
primary degree one, by convergence of the reciprocal square series. -/
theorem negativePole_weierstrassData : WeierstrassData negativePole (fun _ => 1) := by
  refine weierstrassData_const (fun n => neg_ne_zero.mpr (Nat.cast_add_one_ne_zero n)) ?_
  have h := (Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two
  rw [← summable_nat_add_iff 1] at h
  apply h.congr
  intro n
  have he : -((n:ℂ)+1) = -(((n+1:ℕ):ℝ):ℂ) := by simp
  rw [he, norm_neg, norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- The degree-one primary factor at the pole -(n+1) is precisely
the nth Weierstrass factor of reciprocal Gamma. -/
theorem weierstrassFactor_eq_primary (s : ℂ) (n : ℕ) :
    weierstrassFactor s n = weierstrassPrimaryFactor 1 (s / negativePole n) := by
  rw [weierstrassFactor, weierstrassPrimaryFactor, negativePole, div_neg, sub_neg_eq_add]
  simp [neg_div]

/-- The reciprocal Gamma factorization has a simple zero at the origin,
an explicit linear exponential, and a canonical product of degree one. -/
theorem inv_gamma_eq_canonicalProduct (s : ℂ) :
    (Complex.Gamma s)⁻¹ = s * exp ((Real.eulerMascheroniConstant:ℂ)*s) *
      canonicalProduct negativePole 1 s := by
  rw [inv_gamma_eq_weierstrass_tprod, canonicalProduct]
  refine congrArg (fun u : ℂ => s * exp ((Real.eulerMascheroniConstant:ℂ)*s) * u) ?_
  exact tprod_congr fun n => weierstrassFactor_eq_primary s n

/-- Every zero of the canonical product over strictly negative integers
has multiplicity one. -/
theorem analyticOrderAt_canonicalProduct_negativePole (n : ℕ) :
    analyticOrderAt (canonicalProduct negativePole 1) (negativePole n) = 1 := by
  rw [← weierstrassProduct_const, negativePole_weierstrassData.analyticOrderAt_eq]
  have he : {i | negativePole i = negativePole n} = {n} := by
    ext i
    simp [negativePole]
  rw [he, Set.ncard_singleton, Nat.cast_one]

end AnalyticNumberTheory.AnalyticTools.Gamma
