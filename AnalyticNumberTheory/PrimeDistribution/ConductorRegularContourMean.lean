import AnalyticNumberTheory.PrimeDistribution.ConductorCriticalNumerator
import AnalyticNumberTheory.DirichletSeries.SquareSummableMean

/-! # The integrated critical-line mean in the prime contour method -/

noncomputable section
open Complex Finset Real MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.PrimeDistribution

/-- The factored prime numerator is continuous on the critical line throughout
the disjoint union of the finite character groups. -/
theorem continuous_familyPrimeRegular_critical (p : (q : ℕ) × DirichletCharacter ℂ q) (A : ℕ) :
    Continuous (fun t : ℝ => familyPrimeRegular p A ((1/2 : ℂ)+t*I)) := by
  have poly (a : ℕ → ℂ) : Continuous (fun t : ℝ => intervalCharacterPolynomial p.2 a 0 A ((1/2 : ℂ)+t*I)) := by
    rw [intervalCharacterPolynomial_zero]
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      continuous_vertical_dirichletPoly (fun n => a n*p.2 n) A (1/2)
  have ⟨cV,cB⟩ := continuous_familyLFunction_critical p
  exact ((poly _).add ((poly _).mul cB.neg)).sub (((poly _).mul (poly _)).mul cV)

/-- Logarithms of the transition height and analytic conductor are bounded
by fixed multiples of the arithmetic cutoff logarithm. -/
theorem contour_height_logs {Q R X : ℕ} (hX : 1 ≤ X) (hQX : Q ≤ X) (hR₁ : 1 ≤ R) (hR : R ≤ 2*Q) :
    let H := 2*(X : ℝ)+1
    let L := 1+Real.log X
    Real.log H ≤ 3*L ∧ Real.log (R*H) ≤ 5*L := by
  intro H L
  have hx : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hx₀ := zero_lt_one.trans_le hx
  have hh : 0 < H := by dsimp only [H];positivity
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR₁
  have h₁ := Real.log_le_log hh (by dsimp only [H];linarith : H ≤ 3*X)
  have h₂ := Real.log_le_log hr (by exact_mod_cast hR.trans (Nat.mul_le_mul_left 2 hQX) : (R : ℝ) ≤ 2*X)
  rw [Real.log_mul (by norm_num) hx₀.ne'] at h₁ h₂
  rw [Real.log_mul hr.ne' hh.ne']
  dsimp only [L]
  constructor <;> linarith only [h₁,h₂,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<3),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2),Real.log_natCast_nonneg X]

private theorem integral_majorant_sum (w v b : ℝ → ℝ) (iw : Integrable w) (iv : Integrable v) (ib : Integrable b)
    (s c l : ℝ) :
    (∫ t : ℝ, s*(c*w t+v t/l^4+b t/l^8)) =
      s*(c*(∫ t : ℝ, w t)+(∫ t : ℝ, v t)/l^4+(∫ t : ℝ, b t)/l^8) := by
  let f (t : ℝ) := c*w t
  let g (t : ℝ) := v t/l^4
  let h (t : ℝ) := b t/l^8
  have i₁ : Integrable f := iw.const_mul c
  have i₂ : Integrable g := iv.div_const (l^4)
  have i₃ : Integrable h := ib.div_const (l^8)
  have i₁₂ : Integrable (fun t : ℝ => f t+g t) := i₁.add i₂
  change (∫ t : ℝ, s*(f t+g t+h t)) = _
  rw [integral_const_mul s (fun t : ℝ => f t+g t+h t),integral_add i₁₂ i₃,integral_add i₁ i₂]
  simp only [f,g,h,integral_const_mul,integral_div]

set_option maxHeartbeats 400000 in
/-- The critical prime numerator, averaged over Q < q ≤ R ≤ 2Q and
integrated against the whole-line sharp Perron weight, costs
O(Q sqrt(D) (1+log X)^4). All constants are absolute. -/
theorem conductor_regular_integral_mean : ∃ C : ℝ, 0 < C ∧ ∀ {Q R D X : ℕ}, 1 ≤ D → D ≤ Q →
    Q ≤ X → 1 ≤ R → R ≤ 2*Q →
    let W := sharpPerronWeight (1/2) (2*(X : ℝ)+1)
    let M := fun t : ℝ => conductorBlockMean Q R (fun p => ‖familyPrimeRegular p (Q*D) ((1/2 : ℂ)+t*I)‖)
    Integrable (fun t : ℝ => W t*M t) ∧ (∫ t : ℝ, W t*M t) ≤ C*Q*Real.sqrt D*(1+Real.log X)^4 := by
  obtain ⟨K,hK,mass⟩ := sharpPerronWeight_integral
  obtain ⟨C,hC,values⟩ := conductor_sharp_L_fourth_moment
  obtain ⟨E,hE,derivs⟩ := conductor_sharp_deriv_L_fourth_moment
  refine ⟨6000*K+2*C*5^5+2*E*5^9,by positivity,?_⟩
  intro Q R D X hD hDQ hQX hR₁ hR W M
  let H := 2*(X : ℝ)+1
  let L := 1+Real.log X
  let S := Real.sqrt D
  let V (t : ℝ) := conductorBlockMean Q R (fun p => ‖familyLFunction p ((1/2 : ℂ)+t*I)‖^4)
  let B (t : ℝ) := conductorBlockMean Q R (fun p => ‖deriv (familyLFunction p) ((1/2 : ℂ)+t*I)‖^4)
  have hX := hD.trans (hDQ.trans hQX)
  have hH : 2 ≤ H := by dsimp only [H]; linarith only [(Nat.one_le_cast.mpr hX : (1 : ℝ) ≤ X)]
  have hl : 0 < L := by dsimp only [L];positivity
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hW (t : ℝ) : 0 ≤ W t := sharpPerronWeight_nonneg (by linarith : 0 ≤ H) _ _
  obtain ⟨iW,bW⟩ := mass (σ:=1/2) le_rfl hH
  obtain ⟨iV,bV⟩ := values Q hR₁ hH
  obtain ⟨iB,bB⟩ := derivs Q hR₁ hH
  let v (t : ℝ) := W t*V t
  let b (t : ℝ) := W t*B t
  change Integrable v at iV
  change Integrable b at iB
  change (∫ t : ℝ, v t) ≤ _ at bV
  change (∫ t : ℝ, b t) ≤ _ at bB
  change Integrable W at iW
  let g (t : ℝ) := (S*L^3)*((2000*Q)*W t+v t/L^4+b t/L^8)
  have ig : Integrable g := (((iW.const_mul (2000*Q)).add (iV.div_const (L^4))).add (iB.div_const (L^8))).const_mul _
  have hm (t : ℝ) : W t*M t ≤ g t := by
    apply (mul_le_mul_of_nonneg_left (conductor_regular_numerator_le hD hDQ hQX hR t) (hW t)).trans_eq
    change W t*(S*L^3*(2000*Q+V t/L^4+B t/L^8))=_
    dsimp only [g,v,b];ring
  have cM : Continuous M := continuous_finsetSum _ fun p _ => (continuous_familyPrimeRegular_critical p _).norm.const_mul _
  have hM₀ (t : ℝ) : 0 ≤ W t*M t := mul_nonneg (hW t) (sum_nonneg fun _ _ => by positivity)
  have iM : Integrable (fun t : ℝ => W t*M t) := ig.mono'
    (((continuous_sharpPerronWeight (by norm_num : (0 : ℝ)<1/2) H).mul cM).aestronglyMeasurable)
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hM₀ t)]; exact hm t)
  obtain ⟨logH,logRH⟩ := contour_height_logs hX hQX hR₁ hR
  have hlogp : 0 ≤ Real.log ((R : ℝ)*H) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hR₁) (by linarith))
  have mean_bound (c : ℝ) (hc : 0 < c) (k : ℕ) {u : ℝ} (hu : u ≤ c*R*(Real.log (R*H))^(k+1)) :
      u/L^k ≤ (2*c*5^(k+1))*Q*L := by
    apply (div_le_iff₀ (pow_pos hl k)).mpr
    apply hu.trans
    have hr : (R : ℝ) ≤ 2*Q := by exact_mod_cast hR
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hr hc.le) (pow_le_pow_left₀ hlogp logRH (k+1))
      (pow_nonneg hlogp _) (by positivity)).trans_eq
    change c*(2*Q)*(5*L)^(k+1) = _
    rw [mul_pow,pow_succ L];ring
  have hw' : (2000*(Q : ℝ)) * (∫ t : ℝ, W t) ≤ (6000*K)*Q*L := by
    apply (mul_le_mul_of_nonneg_left (bW.trans (mul_le_mul_of_nonneg_left logH hK.le))
      (by positivity : 0 ≤ 2000*(Q : ℝ))).trans_eq
    ring
  refine ⟨iM,(integral_mono iM ig hm).trans ?_⟩
  have equality := integral_majorant_sum W v b iW iV iB (S*L^3) (2000*Q) L
  change (∫ t : ℝ, g t) = _ at equality
  rw [equality]
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hw' (mean_bound C hC 4 bV))
    (mean_bound E hE 8 bB)) (by positivity : 0 ≤ S*L^3)).trans_eq
  dsimp only [S,L];ring

end AnalyticNumberTheory.PrimeDistribution
