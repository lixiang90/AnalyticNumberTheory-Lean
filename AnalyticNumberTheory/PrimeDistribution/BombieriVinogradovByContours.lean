import AnalyticNumberTheory.PrimeDistribution.ContourConductorLogSaving
import AnalyticNumberTheory.PrimeDistribution.DensityMaximalProgressions
import AnalyticNumberTheory.PrimeDistribution.MaximalChebyshevTransfer

/-! # Bombieri–Vinogradov by complex integration on two vertical lines -/

noncomputable section
open Real Finset
open scoped Classical
namespace AnalyticNumberTheory.PrimeDistribution

/-- Bombieri–Vinogradov via the two-contour decomposition, primitive fourth
moments, the conductor large sieve, and Siegel–Walfisz for small conductors. -/
theorem bombieriVinogradov_by_contours : BombieriVinogradovStatement := by
  apply bombieriVinogradov_of_large_x_primitive_mean
  intro A
  let a := max A 0
  have ha : 0 ≤ a := le_max_right ..
  obtain ⟨C,hC,mean⟩ := primitive_contour_maximal_log_saving a ha
  refine ⟨3*a/2+8,by positivity,C,hC,?_⟩
  intro x Q hx hl hQ hcut
  have hw := zero_lt_one.trans_le hl
  have hx₀ : 0 ≤ x := by linarith
  have hlevel : Q ≤ Real.sqrt x/(Real.log x)^(3*a/2+8) := by simpa only [Real.sqrt_eq_rpow] using hcut
  by_cases h4 : 4 ≤ x
  · apply le_trans _ ((mean h4 hQ hlevel).trans (div_le_div_of_nonneg_left (mul_nonneg hC.le hx₀)
      (Real.rpow_pos_of_pos hw A) (Real.rpow_le_rpow_of_exponent_le hl (le_max_left A 0))))
    exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun χ _ => norm_psiChar_le_maximalPsiCharNorm χ hx₀ le_rfl) (by positivity)
  · have hq := hlevel.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by positivity)))
    have htwo : (⌊Q⌋₊ : ℝ) < 2 := (Nat.floor_le (by linarith : 0≤Q)).trans_lt (hq.trans_lt
      ((Real.sqrt_lt' (by norm_num)).mpr (by linarith)))
    rw [Icc_eq_empty_of_lt (by exact_mod_cast htwo : ⌊Q⌋₊ < 2),sum_empty]
    positivity

/-- Both the endpoint and the reduced class can be chosen separately for
every modulus. A real saving A ≥ 0 is obtained at logarithmic cutoff
exponent 3A/2+19/2 by the contour method. -/
theorem bombieriVinogradov_maximal_by_contours (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0<C ∧ ∀ {x Q : ℝ}, 4≤x → 1≤Q → Q≤Real.sqrt x/(Real.log x)^(3*A/2+19/2) →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPsiAPError x q) ≤ C*x/(Real.log x)^A := by
  obtain ⟨K,hK,transfer⟩ := maximal_progression_mean_of_primitive
  obtain ⟨E,hE,pnt⟩ := abs_psi_sub_id_maximal_le_log_power ⌈A+1⌉₊
  obtain ⟨P,hP,prim⟩ := primitive_contour_maximal_log_saving (A+1) (by linarith)
  have h₂ := Real.log_pos one_lt_two
  refine ⟨K*(E+P)+1/Real.log 2,by positivity,?_⟩
  intro x Q hx hQ hcut
  let L := Real.log x
  have hx₀ : 0 ≤ x := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr (by linarith only [hx,Real.exp_one_lt_three])
  have hl := zero_lt_one.trans_le hL
  have hsx := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith : 1 ≤ x))
  have hQx := hcut.trans ((div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hL (by linarith : 0 ≤ 3*A/2+19/2))).trans hsx)
  have hprincipal (y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) :
      |Chebyshev.psi y-y| ≤ E*x/L^(A+1) := by
    apply (pnt hx hy hyx).trans
    apply div_le_div_of_nonneg_left (mul_nonneg hE.le hx₀) (Real.rpow_pos_of_pos hl _)
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil (A+1))
  have hmean := transfer hx hQ hQx hprincipal (prim hx hQ (by
    rwa [show 3*(A+1)/2+8=3*A/2+19/2 by ring]))
  have hlevel : Q ≤ x/L^(A+2) := hcut.trans (div_le_div₀ hx₀ hsx (Real.rpow_pos_of_pos hl _)
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)))
  have herr : Q*L^2/Real.log 2 ≤ (x/L^A)/Real.log 2 := by
    apply div_le_div_of_nonneg_right _ h₂.le
    apply (mul_le_mul_of_nonneg_right hlevel (sq_nonneg _)).trans_eq
    rw [Real.rpow_add hl,Real.rpow_two];field_simp [(Real.rpow_pos_of_pos hl A).ne',hl.ne']
  apply hmean.trans
  change K*(E*x/L^(A+1)+P*x/L^(A+1))*L+Q*L^2/Real.log 2 ≤ _
  apply (add_le_add (le_refl _) herr).trans_eq
  change _ = (K*(E+P)+1/Real.log 2)*x/L^A
  rw [Real.rpow_add hl,Real.rpow_one];field_simp [(Real.rpow_pos_of_pos hl A).ne',hl.ne',h₂.ne']

/-- The first Chebyshev function inherits the same maximal contour level. -/
theorem bombieriVinogradov_maximal_theta_by_contours (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0<C ∧ ∀ {x Q : ℝ}, 4≤x → 1≤Q → Q≤Real.sqrt x/(Real.log x)^(3*A/2+19/2) →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalThetaAPError x q) ≤ C*x/(Real.log x)^A :=
  maximal_mean_transfer_at_real_level (by linarith) (by positivity)
    (fun {x} hx {q} hq => maximalThetaAPError_le_maximalPsi_add_sqrt hx hq)
    (bombieriVinogradov_maximal_by_contours A hA)

/-- The prime-counting function with logarithmic integral main term inherits
the maximal estimate and its explicit level of distribution. -/
theorem bombieriVinogradov_maximal_pi_by_contours (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0<C ∧ ∀ {x Q : ℝ}, 4≤x → 1≤Q → Q≤Real.sqrt x/(Real.log x)^(3*A/2+19/2) →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPiAPError x q) ≤ C*x/(Real.log x)^A :=
  maximal_mean_transfer_at_real_level (by linarith) (by positivity)
    (fun {x} hx {q} hq => maximalPiAPError_le_maximalPsi_add_sqrt hx hq)
    (bombieriVinogradov_maximal_by_contours A hA)

end AnalyticNumberTheory.PrimeDistribution
