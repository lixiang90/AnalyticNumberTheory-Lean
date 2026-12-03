import AnalyticNumberTheory.PrimeDistribution.ReducedPrimeClassMoments

/-! # Centering prime-weighted second moments on the reduced residue classes -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- The variance of θ over the reduced residue classes of one modulus q,
with reference value x/φ(q). -/
def thetaProgressionVariance (x : ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), (thetaAP x q a-x/q.totient)^2

/-- The uncentered second moment of θ over reduced residue classes. -/
def thetaProgressionSquareSum (x : ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), (thetaAP x q a)^2

/-- Replacing the centered second moment by the uncentered one minus x²/φ(q)
leaves exactly a first-moment correction. -/
theorem thetaProgressionVariance_centering (x : ℝ) (q : ℕ) [NeZero q] :
    thetaProgressionVariance x q-(thetaProgressionSquareSum x q-x^2/q.totient) =
      (2*x/q.totient)*(x-∑ a ∈ (range q).filter (fun a => a.Coprime q), thetaAP x q a) := by
  let R := (range q).filter (fun a => a.Coprime q)
  let m : ℝ := q.totient
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hc : R.card=q.totient := by
    rw [Nat.totient_eq_card_coprime]
    apply congrArg card
    ext a
    simp only [R,mem_filter,Nat.coprime_comm]
  have hv : thetaProgressionVariance x q = thetaProgressionSquareSum x q-
      (2*x/m)*(∑ a ∈ R, thetaAP x q a)+m*(x/m)^2 := by
    calc
      _ = ∑ a ∈ R, ((thetaAP x q a)^2-(2*x/m)*(thetaAP x q a)+(x/m)^2) := by
        exact sum_congr rfl fun _ _ => by dsimp only [m]; ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hc]
        rfl
  rw [hv]
  change _-(thetaProgressionSquareSum x q-x^2/m)=(2*x/m)*(x-∑ a ∈ R, thetaAP x q a)
  field_simp
  ring

/-- The first-moment error for each modulus is controlled by the ordinary
prime number theorem and the missing logarithms of the primes dividing q. -/
theorem abs_thetaProgressionVariance_centering {x : ℝ} (hx : 0 ≤ x) (q : ℕ) [NeZero q] :
    |thetaProgressionVariance x q-(thetaProgressionSquareSum x q-x^2/q.totient)| ≤
      (2*x/q.totient)*(|Chebyshev.theta x-x|+Real.log q) := by
  let S := ∑ a ∈ (range q).filter (fun a => a.Coprime q), thetaAP x q a
  obtain ⟨hl,hu⟩ := theta_sub_sum_reduced_thetaAP x q
  have h : |x-S| ≤ |Chebyshev.theta x-x|+Real.log q := by
    have h := abs_sub_le x (Chebyshev.theta x) S
    rw [abs_sub_comm x (Chebyshev.theta x),abs_of_nonneg hl] at h
    exact h.trans (add_le_add le_rfl hu)
  rw [thetaProgressionVariance_centering,abs_mul,abs_of_nonneg (show 0 ≤ 2*x/(q.totient : ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end AnalyticNumberTheory.PrimeDistribution
