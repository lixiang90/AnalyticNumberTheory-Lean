import AnalyticNumberTheory.DirichletLFunctions.EvenTriangularBound
import AnalyticNumberTheory.DirichletLFunctions.TriangularInduction

/-! # Triangular bounds at arbitrary even character level

Interpolation extends the primitive estimate to real endpoints.
Induction from the conductor costs a Möbius divisor sum on the quotient
of levels. Its square-root bound preserves the square root of the level.
-/

noncomputable section

open Finset
open scoped ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- At all nonnegative real endpoints the even primitive bound is √q min(q,x)/2. -/
theorem norm_triangularCharacterSumReal_primitive_even_le (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (he : χ.Even) {x : ℝ} (hx : 0 ≤ x) :
    ‖triangularCharacterSumReal χ x‖ ≤ (Real.sqrt q/2)*min (q : ℝ) x := by
  refine norm_triangularCharacterSumReal_le_of_nat χ (by positivity) (fun N => ?_) hx
  apply (norm_triangularCharacterSum_le_sqrt_mul_min hχ hne he N).trans_eq
  ring

private theorem norm_triangularReal_even_le_linear (hne : χ ≠ 1) (he : χ.Even) {x : ℝ} (hx : 0 ≤ x) :
    ‖triangularCharacterSumReal χ x‖ ≤ Real.sqrt q*x := by
  let d := χ.conductor
  let r := q/d
  let ψ := χ.primitiveCharacter
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hdiv : d ∣ q := χ.conductor_dvd_level
  have hd : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdiv) hd
  have hqr : (q : ℝ) = (d : ℝ)*(r : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
  have hp : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hn : ψ ≠ 1 := by
    intro h
    have hc := hp
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hc
    exact hne (χ.eq_one_iff_conductor_eq_one.mpr hc.symm)
  have he' : ψ.Even := (paritySign_eq_zero_iff _).mp (by
    change paritySign χ.primitiveCharacter = 0
    rw [paritySign_primitiveCharacter]
    exact (paritySign_eq_zero_iff _).mpr he)
  have ht (k : ℕ) (hk : k ∈ r.divisors) :
      ‖(μ k : ℂ)*ψ k*(k : ℂ)*triangularCharacterSumReal ψ (x/k)‖ ≤ |(μ k : ℝ)| *(Real.sqrt d/2*x) := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hk)
    have hW : ‖triangularCharacterSumReal ψ (x/k)‖ ≤ (Real.sqrt d/2)*(x/k) :=
      (norm_triangularCharacterSumReal_primitive_even_le hp hn he' (div_nonneg hx hk'.le)).trans
        (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))
    simp only [norm_mul, Complex.norm_intCast, Complex.norm_natCast]
    calc
      _ ≤ |(μ k : ℝ)| *1*(k : ℝ)*((Real.sqrt d/2)*(x/k)) := by
        gcongr
        exact ψ.norm_le_one k
      _ = _ := by field_simp
  rw [triangularCharacterSumReal_eq_primitive_divisors]
  calc
    _ ≤ ∑ k ∈ r.divisors, |(μ k : ℝ)| *(Real.sqrt d/2*x) := norm_sum_le_of_le _ ht
    _ = (∑ k ∈ r.divisors, |(μ k : ℝ)|)*(Real.sqrt d/2*x) := (sum_mul ..).symm
    _ ≤ (2*Real.sqrt r)*(Real.sqrt d/2*x) :=
      mul_le_mul_of_nonneg_right (sum_abs_moebius_divisors_le_two_sqrt hr) (by positivity)
    _ = _ := by rw [hqr, Real.sqrt_mul (Nat.cast_nonneg d)]; ring

/-- Every even nonprincipal character, including imprimitive ones, satisfies |Wχ(x)| ≤ √q min(q,x). -/
theorem norm_triangularCharacterSumReal_even_le (hne : χ ≠ 1) (he : χ.Even) {x : ℝ} (hx : 0 ≤ x) :
    ‖triangularCharacterSumReal χ x‖ ≤ Real.sqrt q*min (q : ℝ) x := by
  refine norm_triangularCharacterSumReal_le_of_nat χ (Real.sqrt_nonneg _) (fun N => ?_) hx
  have h := norm_triangularReal_even_le_linear hne he (x := ((N%q : ℕ) : ℝ)) (Nat.cast_nonneg _)
  rw [triangularCharacterSumReal_natCast] at h
  rw [← (triangularCharacterSum_periodic_of_even hne he).map_mod_nat N]
  apply h.trans
  gcongr
  exact le_min (by exact_mod_cast (Nat.mod_lt N (NeZero.pos q)).le) (by exact_mod_cast Nat.mod_le N q)

end AnalyticNumberTheory.DirichletLFunctions
