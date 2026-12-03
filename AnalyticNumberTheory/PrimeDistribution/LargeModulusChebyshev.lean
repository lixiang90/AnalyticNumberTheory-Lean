import AnalyticNumberTheory.PrimeDistribution.ReciprocalTotient
import AnalyticNumberTheory.PrimeDistribution.ProgressionCountingBounds
import AnalyticNumberTheory.PrimeDistribution.PrincipalCharacterMainTerm
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovSmallConductors

/-! # Sparse residue classes beyond a square-root-logarithmic modulus -/

noncomputable section

namespace AnalyticNumberTheory.PrimeDistribution

/-- At levels below x the totient ratio is at most an absolute multiple of log x
once log x ≥ 1. -/
theorem div_totient_le_log_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} {q : ℕ}, 0 < q → (q : ℝ) ≤ x → 1 ≤ Real.log x →
      (q : ℝ)/q.totient ≤ C*Real.log x := by
  obtain ⟨K,hK,HK⟩ := div_totient_le_loglog
  refine ⟨10*K,by positivity,?_⟩
  intro x q hq hqx hx
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ := zero_lt_one.trans_le hq₁
  have ht : 0 < Real.log (10*(q : ℝ)) := Real.log_pos (by linarith)
  have h : Real.log (Real.log (10*(q : ℝ))) ≤ 10*Real.log x := calc
    _ ≤ Real.log (10*(q : ℝ)) := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
    _ = Real.log 10 + Real.log q := Real.log_mul (by norm_num) hq₀.ne'
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10),Real.log_le_log hq₀ hqx]
  exact (HK hq).trans ((mul_le_mul_of_nonneg_left h hK.le).trans_eq (by ring))

/-- Above exp(κ sqrt(log x)) an individual class is already sparse enough for
a square-root-logarithmic exponential bound, uniformly at every partial
endpoint. This elementary large-modulus estimate allows the Page window to
extend all the way to x. -/
theorem large_modulus_psiAP_thetaAP {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℝ} {q a : ℕ} [NeZero q],
      1 ≤ Real.log x → 1 ≤ y → y ≤ x → (q : ℝ) ≤ x → Real.exp (κ*Real.sqrt (Real.log x)) ≤ q →
      let R := C*x*Real.exp (-(κ/2)*Real.sqrt (Real.log x))
      |psiAP y q a-y/q.totient| ≤ R ∧ |thetaAP y q a-y/q.totient| ≤ R := by
  obtain ⟨K,hK,HK⟩ := log_rpow_mul_exp_neg_sqrt_log_le 1 (half_pos hκ)
  obtain ⟨J,hJ,HJ⟩ := div_totient_le_log_cutoff
  let P := (Real.log 4+4)*3
  let G := Real.exp ((κ/2)^2/2)
  let B := 2*K+J*K
  let C := B+P*G
  have hP : 0 < P := by dsimp [P]; positivity
  have hG : 0 < G := Real.exp_pos _
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro x y q a _ hL hy hyx hqx hq R
  let L := Real.log x
  let u := Real.sqrt L
  let E := x*Real.exp (-(κ/2)*u)
  have hx₁ := hy.trans hyx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hy₀ := zero_lt_one.trans_le hy
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hE : 0 < E := by dsimp [E]; positivity
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLmul : L*Real.exp (-(κ/2)*u) ≤ K := by simpa only [Real.rpow_one] using HK hL
  have hinv : (q : ℝ)⁻¹ ≤ Real.exp (-κ*u) := by
    rw [neg_mul,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hq
  have hsplit : Real.exp (-κ*u) = Real.exp (-(κ/2)*u)*Real.exp (-(κ/2)*u) := by
    rw [← Real.exp_add]; congr 1 <;> ring
  have hdivExp : x/(q : ℝ) ≤ x*Real.exp (-κ*u) := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hx₀.le
  have hsave : (x/(q : ℝ))*L ≤ K*E := calc
    _ ≤ (x*Real.exp (-κ*u))*L := mul_le_mul_of_nonneg_right hdivExp hL₀
    _ = (L*Real.exp (-(κ/2)*u))*E := by dsimp [E]; rw [hsplit]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hLmul hE.le
  have hmain : y/q.totient ≤ (J*K)*E := calc
    _ ≤ x/q.totient := div_le_div_of_nonneg_right hyx hφ.le
    _ = (x/(q : ℝ))*((q : ℝ)/q.totient) := by field_simp
    _ ≤ (x/(q : ℝ))*(J*L) := mul_le_mul_of_nonneg_left (HJ (NeZero.pos q) hqx hL) (by positivity)
    _ = J*((x/(q : ℝ))*L) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsave hJ.le).trans_eq (by ring)
  have hdiv := (one_le_div hq₀).mpr hqx
  have hπ := (piAP_le_div_add_one hy₀.le (NeZero.pos q) a).trans
    (add_le_add (div_le_div_of_nonneg_right hyx hq₀.le) le_rfl)
  have hθ : thetaAP y q a ≤ 2*(K*E) := calc
    _ ≤ piAP y q a*Real.log y := thetaAP_le_piAP_mul_log y q a
    _ ≤ (x/(q : ℝ)+1)*L := mul_le_mul hπ (Real.log_le_log hy₀ hyx) (Real.log_nonneg hy) (by positivity)
    _ ≤ 2*((x/(q : ℝ))*L) := by linarith only [mul_le_mul_of_nonneg_right hdiv hL₀]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsave (by norm_num)
  have hθ' : |thetaAP y q a-y/q.totient| ≤ B*E := by
    have h := abs_sub (thetaAP y q a) (y/q.totient)
    rw [abs_of_nonneg (thetaAP_nonneg ..),abs_of_nonneg (div_nonneg hy₀.le hφ.le)] at h
    dsimp only [B]
    linarith only [hθ,h,hmain]
  have hroot : Real.sqrt x ≤ G*E := (sqrt_le_exp_sqrtLog_error hx₁ (κ/2)).trans_eq (mul_assoc ..)
  have hdiff := (abs_psiAP_sub_thetaAP_le y q a).trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hyx).trans hroot) hP.le)
  have hR : R=C*E := mul_assoc ..
  rw [hR]
  exact ⟨(abs_sub_le (psiAP y q a) (thetaAP y q a) (y/q.totient)).trans
    ((add_le_add hdiff hθ').trans_eq (by dsimp only [C,P]; ring)),
    hθ'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hP.le hG.le)) hE.le)⟩

end AnalyticNumberTheory.PrimeDistribution
