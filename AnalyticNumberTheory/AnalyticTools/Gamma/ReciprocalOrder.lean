import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SequenceExponent
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.PolynomialGrowth
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalCanonicalProduct
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalEulerLimit

/-! # Order and type of the reciprocal Gamma function -/

noncomputable section
open Complex Filter
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The nonzero Gamma poles have radii 1, 2, 3, … -/
theorem norm_negativePole (n : ℕ) : ‖negativePole n‖ = ((n+1:ℕ):ℝ) := by
  rw [negativePole, norm_neg, ← Nat.cast_add_one, Complex.norm_natCast]

/-- Summability on the nonzero Gamma poles has the harmonic threshold. -/
theorem summable_negativePole_iff (σ : ℝ) :
    Summable (fun n => ‖negativePole n‖ ^ (-σ)) ↔ 1 < σ := by
  simpa using summable_norm_rpow_neg_iff_of_power (a := negativePole) zero_lt_one
    (fun n => by rw [norm_negativePole,Real.rpow_one]) σ

/-- The convergence exponent of the strictly negative integers is one. -/
theorem convergenceExponent_negativePole : convergenceExponent negativePole = 1 := by
  simpa using convergenceExponent_of_power (a := negativePole) zero_lt_one
    (fun n => by rw [norm_negativePole,Real.rpow_one])

private theorem negativePole_ne (n : ℕ) : negativePole n ≠ 0 :=
  neg_ne_zero.mpr (Nat.cast_add_one_ne_zero n)

private theorem negativePole_finite : HasFiniteConvergenceExponent negativePole :=
  ⟨2, zero_lt_two, (summable_negativePole_iff _).mpr one_lt_two⟩

/-- The harmonic series diverges, so primary factors of degree one are necessary. -/
theorem canonicalGenus_negativePole : canonicalGenus negativePole = 1 := by
  apply (canonicalGenus_at_integer negativePole_ne negativePole_finite 0
    (by simpa using convergenceExponent_negativePole)).2.mpr
  rw [summable_negativePole_iff]
  norm_num

/-- The canonical product over the strictly negative integers has exact order one. -/
theorem exactOrder_negativePole_product :
    exactOrder (canonicalProduct negativePole 1) = 1 := by
  simpa only [canonicalGenus_negativePole,convergenceExponent_negativePole] using
    exactOrder_canonicalProduct_minimal negativePole_ne negativePole_finite

/-- The canonical product representation bounds the order of reciprocal Gamma. -/
theorem entireOrderLe_inv_gamma : EntireOrderLe (fun z => (Complex.Gamma z)⁻¹) 1 := by
  have hp : EntireOrderLe (canonicalProduct negativePole 1) 1 := by
    simpa only [canonicalGenus_negativePole,convergenceExponent_negativePole] using
      entireOrderLe_canonicalProduct_convergenceExponent negativePole_ne
        (summable_canonicalGenus negativePole_ne negativePole_finite)
        (convergenceExponent_mem_genus_Icc negativePole_ne negativePole_finite).1
  let Q : Polynomial ℂ := Polynomial.C (Real.eulerMascheroniConstant:ℂ) * Polynomial.X
  have hd : (Q.natDegree:ℝ) ≤ 1 := by
    exact_mod_cast (show Q.natDegree ≤ 1 from Polynomial.natDegree_mul_le.trans (by simp))
  have h := ((entireOrderLe_polynomial_mul_exp Polynomial.X Q).mono hd).mul hp
  simpa only [Q, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Pi.mul_def,
    max_self, ← inv_gamma_eq_canonicalProduct] using h

private theorem norm_half_sub_succ (n : ℕ) :
    ‖(1/2:ℂ) - ((n+1:ℕ):ℂ)‖ = (n:ℝ) + 1/2 := by
  rw [show (1/2:ℂ) - ((n+1:ℕ):ℂ) = -(((n:ℝ)+1/2:ℝ):ℂ) by push_cast; ring,
    norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]

/-- Moving one step to the left on the half-integer lattice multiplies the
absolute value of reciprocal Gamma by n + 1/2. -/
theorem norm_inv_gamma_half_sub_succ (n : ℕ) :
    ‖(Complex.Gamma (1/2 - ((n+1:ℕ):ℂ)))⁻¹‖ =
      ((n:ℝ)+1/2) * ‖(Complex.Gamma (1/2 - (n:ℂ)))⁻¹‖ := by
  rw [inv_gamma_recurrence, norm_mul, norm_half_sub_succ,
    show (1/2:ℂ) - ((n+1:ℕ):ℂ) + 1 = 1/2 - (n:ℂ) by push_cast; ring]

/-- On the negative half-integers reciprocal Gamma eventually exceeds any fixed
exponential by an arbitrarily large factor. -/
theorem tendsto_norm_inv_gamma_half_sub_div_exp (C : ℝ) :
    Tendsto (fun n : ℕ => ‖(Complex.Gamma (1/2 - (n:ℂ)))⁻¹‖ / Real.exp (C*n)) atTop atTop := by
  let u (n : ℕ) := ‖(Complex.Gamma (1/2 - (n:ℂ)))⁻¹‖ / Real.exp (C*n)
  have step (n : ℕ) : u (n+1) = (((n:ℝ)+1/2) / Real.exp C) * u n := by
    unfold u
    rw [norm_inv_gamma_half_sub_succ, Nat.cast_add_one, mul_add, mul_one,
      Real.exp_add, div_mul_div_comm, mul_comm (Real.exp C)]
  have pos (n : ℕ) : 0 < u n := by
    induction n with
    | zero =>
      refine div_pos (norm_pos_iff.mpr (inv_ne_zero (Gamma_ne_zero_of_re_pos ?_))) (Real.exp_pos _)
      norm_num
    | succ n ih => rw [step]; exact mul_pos (by positivity) ih
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * Real.exp C)
  change Tendsto u atTop atTop
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_atTop_mono ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const (pos N))
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, step, pow_succ', mul_assoc]
    exact mul_le_mul ((le_div_iff₀ (Real.exp_pos _)).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
      ih (mul_nonneg (by positivity) (pos N).le) (by positivity)

/-- Reciprocal Gamma is of infinite type at exponent one. -/
theorem not_entireFiniteType_inv_gamma_one :
    ¬ EntireFiniteType (fun z => (Complex.Gamma z)⁻¹) 1 := by
  rintro ⟨_,C,hC,h⟩
  obtain ⟨n,hn,hbig⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_add_atTop_iff_nat 1).mpr (tendsto_norm_inv_gamma_half_sub_div_exp C)).eventually
      (eventually_gt_atTop 1))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle := h (1/2 - ((n+1:ℕ):ℂ)) (by rw [norm_half_sub_succ]; linarith)
  rw [Real.rpow_one, norm_half_sub_succ] at hle
  exact hbig.not_ge ((div_le_one (Real.exp_pos _)).mpr (hle.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by push_cast; linarith) hC))))

/-- The exact order of reciprocal Gamma as an entire function is one. -/
theorem exactOrder_inv_gamma : exactOrder (fun z => (Complex.Gamma z)⁻¹) = 1 := by
  refine le_antisymm (exactOrder_le zero_le_one entireOrderLe_inv_gamma) (le_of_not_gt fun h => ?_)
  exact not_entireFiniteType_inv_gamma_one
    ((entireOrderLe_exactOrder (entireOrderLe_inv_gamma.hasFiniteOrder zero_le_one)).finiteType_of_lt
      h zero_le_one)

end AnalyticNumberTheory.AnalyticTools.Gamma
