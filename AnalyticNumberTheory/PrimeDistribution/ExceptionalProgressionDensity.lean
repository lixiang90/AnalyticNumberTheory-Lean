import AnalyticNumberTheory.PrimeDistribution.ExceptionalProgressionMainTerms
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The exceptional density and its logarithmic integral -/

noncomputable section

open MeasureTheory Set

namespace AnalyticNumberTheory.PrimeDistribution

/-- The signed density χ(a)t^(β−1) of the exceptional power term, or zero when
the modulus has no selected exceptional character. -/
def progressionExceptionalDensity {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) (t : ℝ) : ℝ :=
  match Z with
  | none => 0
  | some z => (z.character a).re * t^(z.beta-1)

/-- The secondary logarithmic integral from two to x in the explicit formula
for ordinary primes in a reduced class. -/
def progressionExceptionalPrimeIntegral {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, progressionExceptionalDensity Z a t / Real.log t

/-- In the exceptional case the class value factors out of the integral. -/
theorem progressionExceptionalPrimeIntegral_some {q : ℕ} [NeZero q] (z : ProgressionExceptionalZero q)
    (a : ℕ) (x : ℝ) : progressionExceptionalPrimeIntegral (some z) a x =
      (z.character a).re * ∫ t in (2 : ℝ)..x, t^(z.beta-1)/Real.log t := by
  simp only [progressionExceptionalPrimeIntegral,progressionExceptionalDensity,mul_div_assoc,intervalIntegral.integral_const_mul]

/-- The derivative of the signed progression main term is (1−χ(a)t^(β−1))/φ(q). -/
theorem hasDerivAt_progressionPowerMain {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (progressionPowerMain Z a)
      ((1-progressionExceptionalDensity Z a t)/(q.totient : ℝ)) t := by
  cases Z with
  | none =>
    change HasDerivAt (fun u : ℝ => (u-0)/(q.totient : ℝ)) ((1-0)/(q.totient : ℝ)) t
    simpa only [sub_zero] using (hasDerivAt_id' t).div_const (q.totient : ℝ)
  | some z =>
    have hb : z.beta ≠ 0 := by linarith [z.half_le]
    have hd := Real.hasDerivAt_rpow_const (p:=z.beta) (x:=t) (.inl ht.ne')
    have h : HasDerivAt (fun u : ℝ => (z.character a).re*(u^z.beta/z.beta)) ((z.character a).re*t^(z.beta-1)) t := by
      convert (hd.div_const z.beta).const_mul (z.character a).re using 1
      field_simp [hb]
    exact ((hasDerivAt_id' t).sub h).div_const (q.totient : ℝ)

/-- The exceptional density is continuous throughout every positive interval. -/
theorem continuousOn_progressionExceptionalDensity {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) : ContinuousOn (progressionExceptionalDensity Z a) (Ioi 0) := by
  cases Z with
  | none => exact continuousOn_const
  | some z =>
    intro t ht
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const t (z.beta-1) (.inl (ne_of_gt ht)))).continuousWithinAt

/-- Dividing the density of the progression main term by log t and integrating
gives (Li(x)−χ(a)∫₂ˣ t^(β−1)/log(t) dt)/φ(q), with Li(2)=0. -/
theorem integral_progression_density_div_log {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, ((1-progressionExceptionalDensity Z a t)/(q.totient : ℝ))/Real.log t) =
      (logIntegral x-progressionExceptionalPrimeIntegral Z a x)/(q.totient : ℝ) := by
  have h₀ : Icc (2 : ℝ) x ⊆ Ioi 0 := fun _ ht => zero_lt_two.trans_le ht.1
  have hl₀ : ContinuousOn Real.log (Icc (2 : ℝ) x) :=
    Real.continuousOn_log.mono (fun _ ht => (zero_lt_two.trans_le ht.1).ne')
  have hl : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Icc 2 x) :=
    hl₀.inv₀ (fun _ ht => (Real.log_pos (one_lt_two.trans_le ht.1)).ne')
  have hd := (continuousOn_progressionExceptionalDensity Z a).mono h₀
  have hi : IntervalIntegrable (fun t => progressionExceptionalDensity Z a t/Real.log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    intro t ht
    exact (hd t ht).div (hl₀ t ht) (Real.log_pos (one_lt_two.trans_le ht.1)).ne'
  have he (t : ℝ) : ((1-progressionExceptionalDensity Z a t)/(q.totient : ℝ))/Real.log t =
      ((Real.log t)⁻¹-progressionExceptionalDensity Z a t/Real.log t)/(q.totient : ℝ) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hl.intervalIntegrable_of_Icc hx) hi]
  rfl

end AnalyticNumberTheory.PrimeDistribution
