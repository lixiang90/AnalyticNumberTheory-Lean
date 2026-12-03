import AnalyticNumberTheory.PrimeDistribution.ExceptionalProgressionMainTerms
import AnalyticNumberTheory.PrimeDistribution.PrincipalCharacterMainTerm

/-! # The possible exceptional term in ψ and θ for every reduced class -/

noncomputable section

open Complex
open scoped Classical

namespace AnalyticNumberTheory.PrimeDistribution

/-- The small Page modulus window lies below the counting cutoff already at x=2. -/
theorem page_height_le_cutoff {κ x : ℝ} (hκ : κ ≤ 1/4) (hx : 2 ≤ x) :
    Real.exp (κ*Real.sqrt (Real.log x)) ≤ x := by
  have hx₀ : 0 < x := by linarith
  have hL : (1/2 : ℝ) ≤ Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1/2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log zero_lt_two hx)
  have hs : (1/4 : ℝ) ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le (by linarith)
  have h := mul_le_mul_of_nonneg_right (hκ.trans hs) (Real.sqrt_nonneg (Real.log x))
  rw [Real.mul_self_sqrt (by linarith)] at h
  exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hx₀)

/-- The Page error scale absorbs absolute endpoint constants for every x ≥ 2. -/
theorem one_le_page_error_scale {c x : ℝ} (hc : c ≤ 1/4) (hx : 2 ≤ x) :
    1 ≤ x*Real.exp (-c*Real.sqrt (Real.log x)) := by
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
  exact page_height_le_cutoff hc hx

/-- A single possible simple real zero gives the signed main terms of both
ψ(y;q,a) and θ(y;q,a) in every reduced class and every 1 ≤ y ≤ x. The exceptional
inducing pair is common to all moduli q ≤ exp(κ sqrt(log x)). -/
theorem page_psiAP_thetaAP_exceptional :
    ∃ κ c C : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ 0 < c ∧ c ≤ κ/2 ∧ 0 < C ∧
      ∀ {x : ℝ}, 2 ≤ x → ∃ e : Σ m : ℕ, DirichletCharacter ℂ m, ∀ {q : ℕ} [NeZero q],
      (q : ℝ) ≤ Real.exp (κ*Real.sqrt (Real.log x)) → ∃ Z : Option (ProgressionExceptionalZero q),
        (∀ z : ProgressionExceptionalZero q, Z = some z →
          (⟨z.character.conductor,z.character.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m) = e) ∧
        ∀ {a : ℕ}, a.Coprime q → ∀ {y : ℝ}, 1 ≤ y → y ≤ x →
          let R := C*x*Real.exp (-c*Real.sqrt (Real.log x))
          |psiAP y q a-progressionPowerMain Z a y| ≤ R ∧ |thetaAP y q a-progressionPowerMain Z a y| ≤ R := by
  obtain ⟨κ,A,hκ,hκ',hA,H⟩ := page_character_models
  obtain ⟨b,B,hb,hB,HB⟩ := principal_psi_sub_linear_uniform_exp
  let c := min b (κ/2)
  let D := max A B
  let P := (Real.log 4+4)*3
  let G := Real.exp (c^2/2)
  let C := D+3+P*G
  have hc : 0 < c := lt_min hb (by positivity)
  have hD : 0 < D := hA.trans_le (le_max_left _ _)
  have hP : 0 < P := by dsimp [P]; positivity
  have hG : 0 < G := Real.exp_pos _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨κ,c,C,hκ,hκ',hc,min_le_right ..,hC,?_⟩
  intro x hx
  obtain ⟨e,He⟩ := H hx
  refine ⟨e,?_⟩
  intro q _ hq
  obtain ⟨Z,hpair,HZ⟩ := He hq
  refine ⟨Z,hpair,?_⟩
  intro a ha y hy hyx R
  let u := Real.sqrt (Real.log x)
  let E := x*Real.exp (-c*u)
  have hx₀ : 0 < x := by linarith
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hE : 0 < E := by dsimp [E]; positivity
  have hE₁ : 1 ≤ E := one_le_page_error_scale (show c ≤ 1/4 from (min_le_right ..).trans (by linarith)) hx
  have rate {r : ℝ} (hr : c ≤ r) : x*Real.exp (-r*u) ≤ E :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hr hu])) hx₀.le
  let F (χ : DirichletCharacter ℂ q) := (if χ=1 then ((y-1 : ℝ) : ℂ) else 0)-exceptionalCharacterCorrection Z χ y
  have HF (χ : DirichletCharacter ℂ q) : ‖psiChar y χ-F χ‖ ≤ D*E := by
    by_cases hχ : χ=1
    · subst χ
      simp only [F,ite_true,eq_self,exceptionalCharacterCorrection_principal,sub_zero]
      exact (HB hx (hq.trans (page_height_le_cutoff hκ' hx)) hy hyx).trans
        ((mul_assoc ..).le.trans (mul_le_mul (le_max_right ..) (rate (min_le_left ..)) (by positivity) hD.le))
    · simp only [F,ite_eq_right hχ,zero_sub,sub_neg_eq_add]
      exact (HZ hχ hy hyx).trans
        ((mul_assoc ..).le.trans (mul_le_mul (le_max_left ..) (rate (min_le_right ..)) (by positivity) hD.le))
  have hav := norm_psiAP_sub_characterClassAverage_le ha y F HF
  dsimp only [F] at hav
  rw [characterClassAverage_page_model ha] at hav
  have hanch : |psiAP y q a-(progressionPowerMain Z a y-progressionPowerMain Z a 1)| ≤ D*E := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hav
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have hfirst : |progressionPowerMain Z a 1| ≤ 3 := (abs_progressionPowerMain_le Z a le_rfl).trans (by
    rw [mul_one]; exact div_le_self (by norm_num) hφ)
  have hψ : |psiAP y q a-progressionPowerMain Z a y| ≤ (D+3)*E := calc
    _ = |(psiAP y q a-(progressionPowerMain Z a y-progressionPowerMain Z a 1))-progressionPowerMain Z a 1| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [hanch,hfirst,hE₁])
  have hroot : Real.sqrt x ≤ G*E := (sqrt_le_exp_sqrtLog_error (by linarith : 1 ≤ x) c).trans_eq (mul_assoc ..)
  have hθ := (abs_psiAP_sub_thetaAP_le y q a).trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hyx).trans hroot) hP.le)
  have hR : R = C*E := mul_assoc ..
  rw [hR]
  constructor
  · exact hψ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hP.le hG.le)) hE.le)
  · have h := abs_sub_le (thetaAP y q a) (psiAP y q a) (progressionPowerMain Z a y)
    rw [abs_sub_comm (thetaAP y q a) (psiAP y q a)] at h
    exact h.trans ((add_le_add hθ hψ).trans_eq (by dsimp only [C,P]; ring))

end AnalyticNumberTheory.PrimeDistribution
