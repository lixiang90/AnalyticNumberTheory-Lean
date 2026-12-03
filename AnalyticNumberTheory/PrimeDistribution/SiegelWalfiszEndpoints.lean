import AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import AnalyticNumberTheory.PrimeDistribution.PrincipalCharacterMainTerm
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovSmallConductors

/-! # The Siegel–Walfisz estimate throughout a counting interval -/

noncomputable section

namespace AnalyticNumberTheory.PrimeDistribution

/-- The discrepancy in θ is bounded by an absolute multiple of its endpoint,
uniformly in every positive modulus and without a coprimality hypothesis. -/
theorem abs_thetaAP_sub_linear_le_endpoint {y : ℝ} (hy : 0 ≤ y) (q a : ℕ) [NeZero q] :
    |thetaAP y q a-y/q.totient| ≤ (Real.log 4+1)*y := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have h := abs_sub (thetaAP y q a) (y/q.totient)
  rw [abs_of_nonneg (thetaAP_nonneg ..),abs_of_nonneg (div_nonneg hy (Nat.cast_nonneg _))] at h
  exact h.trans ((add_le_add ((thetaAP_le_theta ..).trans (Chebyshev.theta_le_log4_mul_x hy))
    (div_le_self hy hφ)).trans_eq (by ring))

/-- If q ≤ (log x)^A, the same square-root-logarithmic error measured at x
works for θ(y;q,a) at every real endpoint 0 ≤ y ≤ x. -/
theorem siegelWalfisz_thetaAP_uniform_endpoints {A : ℝ} (hA : 0 ≤ A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {x y : ℝ} {q a : ℕ} [NeZero q],
      2 ≤ x → (q : ℝ) ≤ (Real.log x)^A → a.Coprime q → 0 ≤ y → y ≤ x →
        |thetaAP y q a-y/q.totient| ≤ C*x*Real.exp (-c*Real.sqrt (Real.log x)) := by
  obtain ⟨B,hB,b,hb,HB⟩ := siegelWalfisz_thetaAP siegelWalfisz (2*A) (by positivity)
  let c := b/2
  let P := Real.log 4+1
  let K := P*Real.exp (2*c)
  let J := P*Real.exp (c^2/2)
  let C := max B (max K J)
  have hc : 0 < c := half_pos hb
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := hB.trans_le (le_max_left ..)
  refine ⟨c,C,hc,hC,?_⟩
  intro x y q a _ hx hq ha hy hyx
  let L := Real.log x
  let u := Real.sqrt L
  let E := x*Real.exp (-c*u)
  have hx₀ : 0 < x := by linarith
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hE : 0 < E := by dsimp [E]; positivity
  have htriv : |thetaAP y q a-y/q.totient| ≤ P*y := abs_thetaAP_sub_linear_le_endpoint hy q a
  rw [mul_assoc]
  change _ ≤ C*E
  by_cases hinit : L ≤ 4
  · have hu : u ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have h1 : 1 ≤ Real.exp (2*c)*Real.exp (-c*u) := by
      rw [←Real.exp_add,Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hu hc.le]
    have hscale := mul_le_mul_of_nonneg_left h1 (mul_nonneg hP.le hx₀.le)
    calc
      _ ≤ P*x := htriv.trans (mul_le_mul_of_nonneg_left hyx hP.le)
      _ ≤ K*E := by dsimp only [K,E]; linarith only [hscale]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left K J).trans (le_max_right ..)) hE.le
  by_cases hy' : y ≤ Real.sqrt x
  · have hsave := (sqrt_le_exp_sqrtLog_error (by linarith : 1 ≤ x) c).trans_eq (mul_assoc ..)
    calc
      _ ≤ P*(Real.exp (c^2/2)*E) := htriv.trans (mul_le_mul_of_nonneg_left (hy'.trans hsave) hP.le)
      _ = J*E := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right K J).trans (le_max_right ..)) hE.le
  have hy₀ := (Real.sqrt_pos.mpr hx₀).trans_le (le_of_not_ge hy')
  have hly := Real.log_le_log (Real.sqrt_pos.mpr hx₀) (le_of_not_ge hy')
  rw [Real.log_sqrt hx₀.le] at hly
  have hyL : 2 ≤ Real.log y := by change L/2 ≤ Real.log y at hly; linarith
  have hy₂ : 2 ≤ y := by
    by_contra! hh
    have hh' := Real.log_le_log hy₀ hh.le
    linarith [Real.log_two_lt_d9]
  have hyL₀ : 0 ≤ Real.log y := by linarith
  have hyq : (q : ℝ) ≤ (Real.log y)^(2*A) := hq.trans (calc
    L^A ≤ ((Real.log y)^2)^A := Real.rpow_le_rpow hL (by
      change L/2 ≤ Real.log y at hly
      nlinarith only [hly,mul_le_mul_of_nonneg_right hyL hyL₀]) hA
    _ = _ := by simpa only [Real.rpow_two] using (Real.rpow_mul hyL₀ 2 A).symm)
  have hu := Real.sqrt_le_sqrt (show L ≤ 4*Real.log y by dsimp only [L]; linarith)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt (4 : ℝ)=2 by norm_num] at hu
  have he : -b*Real.sqrt (Real.log y) ≤ -c*u := by
    dsimp only [c,u]
    linarith only [mul_le_mul_of_nonneg_left hu hb.le]
  have H := HB y q a hy₂ (NeZero.pos q) hyq ha
  exact H.trans ((mul_assoc ..).le.trans (mul_le_mul (le_max_left ..)
    (mul_le_mul hyx (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hx₀.le) (by positivity) hC.le))

/-- Losing an arbitrary fixed power of the logarithm gives an inverse-logarithm
bound uniform at all endpoints for every logarithmic range of moduli. -/
theorem siegelWalfisz_thetaAP_uniform_log_power {A : ℝ} (hA : 0 ≤ A) (R : ℝ) :
    ∃ C > 0, ∀ {x y : ℝ} {q a : ℕ} [NeZero q],
      3 ≤ x → (q : ℝ) ≤ (Real.log x)^A → a.Coprime q → 0 ≤ y → y ≤ x →
        |thetaAP y q a-y/q.totient| ≤ C*x/(Real.log x)^R := by
  obtain ⟨c,B,hc,hB,HB⟩ := siegelWalfisz_thetaAP_uniform_endpoints hA
  obtain ⟨K,hK,HK⟩ := log_rpow_mul_exp_neg_sqrt_log_le R hc
  refine ⟨B*K,by positivity,?_⟩
  intro x y q a _ hx hq ha hy hyx
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).mpr (Real.exp_one_lt_three.le.trans hx)
  apply (HB (by linarith) hq ha hy hyx).trans
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _)).mpr
  calc
    _ = B*x*((Real.log x)^R*Real.exp (-c*Real.sqrt (Real.log x))) := by ring
    _ ≤ B*x*K := mul_le_mul_of_nonneg_left (HK hL) (mul_nonneg hB.le hx₀.le)
    _ = _ := by ring

end AnalyticNumberTheory.PrimeDistribution
