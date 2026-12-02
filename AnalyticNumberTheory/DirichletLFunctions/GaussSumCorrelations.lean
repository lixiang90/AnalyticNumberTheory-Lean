import AnalyticNumberTheory.DirichletLFunctions.GaussFrequencyReduction

/-! # Correlations of Gauss sums across the character group

Orthogonality on units evaluates the product of two finite character
transforms. For additive phases the diagonal kernel is a Ramanujan sum
at the difference of the frequencies.
-/

noncomputable section

open Finset
open scoped Classical ComplexConjugate ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Bilinear orthogonality for the unnormalized character transform on the unit group modulo q. -/
theorem character_unit_transform_inner (F G : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, (∑ u : (ZMod q)ˣ, χ u * F u) * conj (∑ v : (ZMod q)ˣ, χ v * G v)) =
      (q.totient : ℂ) * ∑ u, F u * conj (G u) := by
  have hterm (χ : DirichletCharacter ℂ q) :
      (∑ u : (ZMod q)ˣ, χ u * F u) * conj (∑ v : (ZMod q)ˣ, χ v * G v) =
        ∑ v : (ZMod q)ˣ, ∑ u : (ZMod q)ˣ, (χ u * star (χ v)) * (F u * conj (G v)) := by
    rw [map_sum, mul_sum]
    apply sum_congr rfl
    intro v _
    rw [map_mul, sum_mul]
    apply sum_congr rfl
    intro u _
    change _ = (χ u * conj (χ v)) * _
    ring
  have hker (u v : (ZMod q)ˣ) : (∑ χ : DirichletCharacter ℂ q, χ u * star (χ v)) =
      if u = v then (q.totient : ℂ) else 0 := by
    simpa only [Units.val_inj] using sum_chars_mul_conj_eq (u : ZMod q) v.isUnit
  calc
    _ = ∑ v : (ZMod q)ˣ, ∑ u : (ZMod q)ˣ,
          (∑ χ : DirichletCharacter ℂ q, χ u * star (χ v)) * (F u * conj (G v)) := by
      simp_rw [hterm]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      simp_rw [hker]
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      simp [ite_mul]

/-- Summing the Gauss correlations over all characters gives φ(q) times the principal Gauss sum
at the frequency difference, that is, the Ramanujan sum. -/
theorem sum_gaussSum_mul_conj (r h : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, gaussSum χ r * conj (gaussSum χ h)) =
      (q.totient : ℂ) * gaussSum (1 : DirichletCharacter ℂ q) (r-h) := by
  simp_rw [gaussSum_eq_sum_units]
  rw [character_unit_transform_inner (fun u : (ZMod q)ˣ => ZMod.stdAddChar (r*(u : ZMod q)))
    (fun u : (ZMod q)ˣ => ZMod.stdAddChar (h*(u : ZMod q)))]
  apply congrArg (fun z : ℂ => (q.totient : ℂ)*z)
  apply sum_congr rfl
  intro u _
  simp only [MulChar.one_apply_coe, one_mul]
  have hc (a : ZMod q) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [hc, ← AddChar.map_add_eq_mul]
  apply congrArg (fun z : ZMod q => ZMod.stdAddChar z)
  ring

/-- At integral frequencies the character correlation has an explicit Möbius divisor sum. -/
theorem sum_gaussSum_mul_conj_eq_divisors (r h : ℤ) :
    (∑ χ : DirichletCharacter ℂ q, gaussSum χ (r : ZMod q) * conj (gaussSum χ (h : ZMod q))) =
      (q.totient : ℂ) * ∑ d ∈ (Nat.gcd (r-h).natAbs q).divisors, (μ (q/d) : ℂ) * d := by
  rw [sum_gaussSum_mul_conj, ← Int.cast_sub, gaussSum_principal_eq_ramanujan]

/-- The total squared norm at any frequency is φ(q)². -/
theorem sum_norm_gaussSum_sq (r : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ r‖^2) = (q.totient : ℝ)^2 := by
  have h := sum_gaussSum_mul_conj r r
  rw [sub_self, gaussSum_eq_sum_units] at h
  simp only [zero_mul, AddChar.map_zero_eq_one, MulChar.one_apply_coe, mul_one, sum_const,
    card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul] at h
  have h' := congrArg Complex.re h
  have he (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  simp only [Complex.re_sum, he] at h'
  rw [h']
  simp [Complex.mul_re, pow_two]

end AnalyticNumberTheory.DirichletLFunctions
