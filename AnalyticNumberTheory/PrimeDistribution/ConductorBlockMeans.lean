import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovBilinear

/-! # Reciprocal-totient means over an interval of primitive conductors -/

noncomputable section
open Finset
open scoped Classical
namespace AnalyticNumberTheory.PrimeDistribution

/-- The primitive characters with conductor strictly above Q and at most R. -/
def conductorBlockCharacters (Q R : ℕ) : Finset ((q : ℕ) × DirichletCharacter ℂ q) :=
  (Ioc Q R).sigma fun q => univ.filter fun χ : DirichletCharacter ℂ q => χ.IsPrimitive

/-- Integration of a real function on a finite conductor interval with weight 1/φ(q). -/
def conductorBlockMean (Q R : ℕ) (f : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ) : ℝ :=
  ∑ p ∈ conductorBlockCharacters Q R, (p.1.totient : ℝ)⁻¹ * f p

/-- Evaluate the conductor mean by first summing over primitive characters at each modulus. -/
theorem conductorBlockMean_eq_sum (Q R : ℕ) (f : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ) :
    conductorBlockMean Q R f = ∑ q ∈ Ioc Q R, (q.totient : ℝ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, f ⟨q,χ⟩ := by
  simp only [conductorBlockMean, conductorBlockCharacters, sum_sigma, mul_sum]

/-- Pointwise domination on the conductor interval passes to its mean. -/
theorem conductorBlockMean_mono {Q R : ℕ} {f g : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ}
    (h : ∀ p ∈ conductorBlockCharacters Q R, f p ≤ g p) :
    conductorBlockMean Q R f ≤ conductorBlockMean Q R g :=
  sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (by positivity)

/-- A common scalar factors out of the conductor mean. -/
theorem conductorBlockMean_const_mul (Q R : ℕ) (c : ℝ) (f : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ) :
    conductorBlockMean Q R (fun p => c*f p) = c*conductorBlockMean Q R f := by
  simp only [conductorBlockMean, mul_sum, mul_left_comm]

/-- Finite sums commute with a conductor-interval mean. -/
theorem conductorBlockMean_sum {ι : Type*} (Q R : ℕ) (J : Finset ι)
    (f : ι → ((q : ℕ) × DirichletCharacter ℂ q) → ℝ) :
    conductorBlockMean Q R (fun p => ∑ j ∈ J, f j p) = ∑ j ∈ J, conductorBlockMean Q R (f j) := by
  simp only [conductorBlockMean, mul_sum]
  exact sum_comm

/-- Weighted Cauchy–Schwarz for two functions on the same conductor interval. -/
theorem conductorBlockMean_mul_le (Q R : ℕ) (f g : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ) :
    conductorBlockMean Q R (fun p => f p*g p) ≤
      Real.sqrt (conductorBlockMean Q R (fun p => (f p)^2)) *
      Real.sqrt (conductorBlockMean Q R (fun p => (g p)^2)) := by
  let w (p : (q : ℕ) × DirichletCharacter ℂ q) := (p.1.totient : ℝ)⁻¹
  have hw p : 0 ≤ w p := by dsimp [w]; positivity
  have h := Real.sum_mul_le_sqrt_mul_sqrt (conductorBlockCharacters Q R)
    (fun p => Real.sqrt (w p)*f p) (fun p => Real.sqrt (w p)*g p)
  have he p : Real.sqrt (w p)*f p*(Real.sqrt (w p)*g p) = w p*(f p*g p) := by
    rw [show Real.sqrt (w p)*f p*(Real.sqrt (w p)*g p) =
      (Real.sqrt (w p))^2*(f p*g p) by ring, Real.sq_sqrt (hw p)]
  simpa only [mul_pow, Real.sq_sqrt (hw _), he, conductorBlockMean, w] using h

end AnalyticNumberTheory.PrimeDistribution
