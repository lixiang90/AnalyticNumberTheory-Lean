import AnalyticNumberTheory.DirichletLFunctions.GeneralizedRiemannHypothesis
import AnalyticNumberTheory.PrimeDistribution.CharacterReciprocalOrdinates
import AnalyticNumberTheory.PrimeDistribution.SignedCharacterExplicitFormula

/-! # Square-root cancellation in nonprincipal character sums under GRH -/

noncomputable section
open Finset AnalyticNumberTheory.DirichletLFunctions
namespace AnalyticNumberTheory.PrimeDistribution

/-- Under GRH the regularized Perron zero sum has a square-root endpoint
factor and at most two logarithmic factors in the height and modulus. -/
theorem norm_characterPerronZeroSum_of_grh (h : GeneralizedRiemannHypothesisProp)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) :
    ‖characterPerronZeroSum χ x T‖ ≤ (32*Real.sqrt x)*
      (36*jensenUnitZeroDensityConst*Real.log ((q : ℝ)*(2*T+5))*(1+Real.log (T+1))) := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b := (32*Real.sqrt x)*∑ z ∈ characterStripZeros χ T,
    (characterZeroMultiplicity χ z : ℝ)/(1+|z.im|))
  · rw [mul_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨hl,hu,_,_,he⟩ := (mem_characterStripZeros _).mp hz
    have H := norm_perronDifferenceWeight_le_reflected hx hl
    rw [h χ he hl hu,show (1 : ℝ)-1/2=1/2 by norm_num,←Real.sqrt_eq_rpow] at H
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_left (sum_characterZeroMultiplicity_div_one_add_abs_im hχ hT) (by positivity)

/-- The nonprincipal twisted Chebyshev sum is O(sqrt(x) (1+log(qx))²)
under GRH, with a constant independent of the level and the character. -/
theorem nonprincipal_psi_character_of_grh (h : GeneralizedRiemannHypothesisProp) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {x : ℝ}, 4 ≤ x → ‖psiChar x χ‖ ≤ C*Real.sqrt x*(1+Real.log ((q : ℝ)*x))^2 := by
  obtain ⟨C,hC,HC⟩ := nonprincipal_psi_signed_explicit_formula
  let J := jensenUnitZeroDensityConst
  have hJ : 0 < J := jensenUnitZeroDensityConst_pos
  refine ⟨C+4608*J,by positivity,?_⟩
  intro q _ χ hχ x hx
  let T := Real.sqrt x
  let L := 1+Real.log ((q : ℝ)*x)
  let Z := characterPerronZeroSum χ x T
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq₀ := zero_lt_one.trans_le hq
  have hT : 1 ≤ T := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx₁
  have hTx : T ≤ x := Real.sqrt_le_iff.mpr ⟨hx₀.le, by nlinarith only [sq_nonneg (x-1),hx₁]⟩
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq hx₁)]
  have hparts : L=1+Real.log q+Real.log x := by dsimp only [L]; rw [Real.log_mul hq₀.ne' hx₀.ne']; ring
  have hTpow : 2*T+5 ≤ x^2 := by nlinarith only [hTx,hx,sq_nonneg (x-3)]
  have hlog : Real.log (2*T+5) ≤ 2*Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < 2*T+5) hTpow
  have hl₁ : Real.log ((q : ℝ)*(2*T+5)) ≤ 2*L := by
    rw [Real.log_mul hq₀.ne' (by linarith : (2*T+5) ≠ 0)]
    linarith only [hparts,Real.log_nonneg hq,hlog]
  have hl₂ : 1+Real.log (T+1) ≤ 2*L := by
    have ht := Real.log_le_log (by linarith : 0 < T+1) (by linarith : T+1 ≤ 2*T+5)
    linarith only [hparts,Real.log_nonneg hq,ht,hlog]
  have hprod := mul_le_mul hl₁ hl₂
    (by linarith only [Real.log_nonneg (by linarith : 1 ≤ T+1)] : 0 ≤ 1+Real.log (T+1)) (by positivity)
  have hzero := norm_characterPerronZeroSum_of_grh h hχ hx₁ hT
  have hzero' : ‖Z‖ ≤ (4608*J)*T*L^2 := by
    apply hzero.trans
    change (32*T)*(36*J*_ * _) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.sqrt_nonneg x) hJ.le)]
  have he : ‖psiChar x χ+Z‖ ≤ C*T*L^2 := HC hχ hx hx₁ le_rfl
  have H := norm_sub_le (psiChar x χ+Z) Z
  rw [add_sub_cancel_right] at H
  exact H.trans ((add_le_add he hzero').trans_eq (by ring))

end AnalyticNumberTheory.PrimeDistribution
