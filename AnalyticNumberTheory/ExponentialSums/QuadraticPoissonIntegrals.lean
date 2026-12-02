import AnalyticNumberTheory.ExponentialSums.FiniteIntervalPoisson
import AnalyticNumberTheory.ExponentialSums.CompletePowerFourier
import AnalyticNumberTheory.AnalyticTools.FresnelIntegrals

/-! # Poisson coefficients of a quadratic phase

Completing the square in the Fourier integral turns the even and odd
frequencies into translates of a single Fresnel integral. The odd
translates carry a constant fourth root of unity.
-/

noncomputable section

open Finset Real Complex MeasureTheory Filter
open scoped Topology

namespace AnalyticNumberTheory.ExponentialSums

/-- The kth integral in the finite Poisson expansion of the quadratic Gauss sum. -/
def quadraticPoissonCoeff (q : ℕ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..q, e (t ^ 2 / q - k * t)

/-- The Fourier integrals of the quadratic phase sum to the complete Gauss sum. -/
theorem hasSum_quadraticPoissonCoeff (q : ℕ) [NeZero q] :
    HasSum (quadraticPoissonCoeff q) (completeExpSum q 1 2) := by
  let F (t : ℝ) := e (t ^ 2 / q)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  let D (t : ℝ) := (2 * t / q) • ((2 * Real.pi * Complex.I) * F t)
  have he (u : ℝ) : HasDerivAt e ((2 * Real.pi * Complex.I) * e u) u := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul ((2 : ℂ) * Real.pi)).mul_const Complex.I
    exact h.cexp.congr_deriv (by simp [e]; ring)
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    simpa [F, D, Function.comp_def] using
      (he (t ^ 2 / q)).scomp t ((hasDerivAt_pow 2 t).div_const (q : ℝ))
  have hDc : Continuous D := by unfold D F e; fun_prop
  have hend : F q = F 0 := by
    simp only [F, zero_pow (by decide : 2 ≠ 0), zero_div, e_zero]
    rw [show (q : ℝ) ^ 2 / q = q by field_simp, e_natCast]
  have H := hasSum_finiteIntervalPoisson q hend
    (fun t _ => hd t) hDc.continuousOn
  have hc (k : ℤ) : (∫ t in (0 : ℝ)..q, e (-(k : ℝ) * t) * F t) = quadraticPoissonCoeff q k := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [F]
    rw [← e_add]
    congr 1
    ring
  have hsamp : (∑ r ∈ range q, F r) = completeExpSum q 1 2 := by
    unfold completeExpSum
    apply sum_congr rfl
    intro r _
    simp [F, e]
  rwa [funext hc, hsamp] at H

/-- An individual quadratic Fourier coefficient is a translated Fresnel integral. -/
theorem quadraticPoissonCoeff_complete_square (q : ℕ) [NeZero q] (k : ℤ) :
    quadraticPoissonCoeff q k = e (-(q : ℝ) * k ^ 2 / 4) *
      ∫ t in (-(k : ℝ) * q / 2)..((q : ℝ) - k * q / 2), e (t ^ 2 / q) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  let c : ℝ := -(k : ℝ) * q / 2
  have hp (t : ℝ) : t ^ 2 / q - k * t = -(q : ℝ) * k ^ 2 / 4 + (t + c) ^ 2 / q := by
    dsimp only [c]
    field_simp [hq]
    ring
  let W (t : ℝ) := e (t ^ 2 / q)
  have htranslate : (∫ t in (0 : ℝ)..q, W (t + c)) = ∫ t in c..((q : ℝ) + c), W t := by
    simpa only [zero_add] using intervalIntegral.integral_comp_add_right (a := 0) (b := (q : ℝ)) W c
  calc
    _ = ∫ t in (0 : ℝ)..q, e (-(q : ℝ) * k ^ 2 / 4) * W (t + c) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact (congrArg e (hp t)).trans (e_add _ _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, htranslate]
      simp only [c, W, neg_mul, neg_div, sub_eq_add_neg]

/-- Integral of the quadratic phase on the zth cell with offset c. -/
def quadraticFresnelCell (q : ℕ) (c : ℝ) (z : ℤ) : ℂ :=
  ∫ t in (((z : ℝ) + c) * q)..(((z : ℝ) + 1 + c) * q), e (t ^ 2 / q)

/-- Even Fourier frequencies give cells with integral endpoints in units of q. -/
theorem quadraticPoissonCoeff_even (q : ℕ) [NeZero q] (z : ℤ) :
    quadraticPoissonCoeff q (-(2 * z)) = quadraticFresnelCell q 0 z := by
  rw [quadraticPoissonCoeff_complete_square]
  have hp : -(q : ℝ) * ((-(2 * z) : ℤ) : ℝ) ^ 2 / 4 = ((-(q : ℤ) * z ^ 2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hp, e_intCast, one_mul, quadraticFresnelCell]
  congr 1 <;> push_cast <;> ring

/-- Odd Fourier frequencies give half-shifted cells with the common phase e(-q/4). -/
theorem quadraticPoissonCoeff_odd (q : ℕ) [NeZero q] (z : ℤ) :
    quadraticPoissonCoeff q (-(2 * z + 1)) = e (-(q : ℝ) / 4) * quadraticFresnelCell q (1/2) z := by
  rw [quadraticPoissonCoeff_complete_square]
  have hp : -(q : ℝ) * ((-(2 * z + 1) : ℤ) : ℝ) ^ 2 / 4 =
      -(q : ℝ) / 4 + ((-(q : ℤ) * (z ^ 2 + z) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hp, e_add_int, quadraticFresnelCell]
  congr 2 <;> push_cast <;> ring

end AnalyticNumberTheory.ExponentialSums
