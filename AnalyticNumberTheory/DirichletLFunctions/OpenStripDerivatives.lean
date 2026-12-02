import AnalyticNumberTheory.DirichletLFunctions.SubcriticalCharacterGrowth
import Mathlib.Analysis.Complex.Liouville

/-! # All derivatives on a fixed line of the open critical strip -/

noncomputable section

open Complex Real Set Metric

namespace AnalyticNumberTheory.DirichletLFunctions

/-- On any fixed line 0 < σ < 1, the kth derivative has Pólya–Vinogradov length to
the power 1−σ, with only k additional logarithms, uniformly in the modulus and height. -/
theorem norm_iteratedDeriv_LFunction_open_strip_polya {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {s : ℂ}, s.re = σ →
        ‖iteratedDeriv k χ.LFunction s‖ ≤ C*(Real.sqrt q*Real.log q*(|s.im|+2))^(1-σ)*
          (Real.log ((q:ℝ)*(|s.im|+2)))^k := by
  let c := min (σ/2) ((1-σ)/2)
  let D := 1+1/((1-σ)/2)+4/(σ/2)
  have hc : 0 < c := lt_min (by linarith [hσ.1]) (by linarith [hσ.2])
  have hcσ : c ≤ σ/2 := min_le_left ..
  have hc1 : c ≤ (1-σ)/2 := min_le_right ..
  have hD : 0 < D := by dsimp [D]; positivity [hσ.1,hσ.2]
  refine ⟨(k.factorial : ℝ)*(D*(2*Real.exp 2))*(2/c)^k,by positivity,?_⟩
  intro q _ hq χ hχ s hsr
  let Y := (q:ℝ)*(|s.im|+2)
  let H := Real.sqrt q*Real.log q*(|s.im|+2)
  let r := c/(1+Real.log Y)
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hY : 4 ≤ Y := by
    dsimp [Y]
    nlinarith only [mul_le_mul hq2
      (show 2≤|s.im|+2 by linarith [abs_nonneg s.im]) (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg (α:=ℝ) q)]
  have hY0 : 0 < Y := by linarith
  have hlog : 1 ≤ Real.log Y := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<4) hY
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at he
    norm_num at he
    linarith [Real.log_two_gt_d9]
  have hr : 0 < r := by dsimp [r]; positivity
  have hrc : r ≤ c := div_le_self hc.le (by linarith)
  have hr1 : r ≤ 1 := by linarith [hσ.2]
  have hrlog : r*Real.log Y ≤ 1 := by
    have he : r*(1+Real.log Y)=c := div_mul_cancel₀ _ (by linarith)
    linarith only [show 0≤r by positivity,show c≤1 by linarith [hσ.2],show r+r*Real.log Y=c by linarith only [he]]
  obtain ⟨hH,hH2⟩ := polya_length_bounds hq s.im
  change 1 ≤ H at hH
  change H ≤ Y^2 at hH2
  have hH0 := zero_lt_one.trans_le hH
  have hHr : H^r ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hH0]
    apply Real.exp_le_exp.mpr
    have he := Real.log_le_log hH0 hH2
    rw [Real.log_pow] at he
    norm_num at he
    nlinarith only [mul_le_mul_of_nonneg_right he hr.le,hrlog]
  let B := D*(2*Real.exp 2)*H^(1-σ)
  have hb (z : ℂ) (hz : z ∈ sphere s r) : ‖χ.LFunction z‖ ≤ B := by
    have hd : ‖z-s‖=r := by simpa [dist_eq_norm] using mem_sphere.mp hz
    have hre : |z.re-s.re| ≤ r := by simpa only [sub_re,hd] using abs_re_le_norm (z-s)
    have him : |z.im-s.im| ≤ r := by simpa only [sub_im,hd] using abs_im_le_norm (z-s)
    have hlow : σ/2 ≤ z.re := by linarith [(abs_le.mp hre).1]
    have hhi : (1-σ)/2 ≤ 1-z.re := by linarith [(abs_le.mp hre).2]
    have hzσ : z.re ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
    have hcoeff : 1+1/(1-z.re)+4/z.re ≤ D := by
      dsimp [D]; gcongr <;> linarith [hσ.1,hσ.2]
    have he : |z.im| ≤ |s.im|+r := calc
      _ ≤ |s.im|+|z.im-s.im| := by simpa using abs_add_le s.im (z.im-s.im)
      _ ≤ _ := add_le_add_right him _
    have hqlog := Real.log_nonneg (show 1≤(q:ℝ) by linarith)
    have hZ : Real.sqrt q*Real.log q*(|z.im|+2) ≤ 2*H := by
      dsimp [H]
      calc _ ≤ Real.sqrt q*Real.log q*(2*(|s.im|+2)) := mul_le_mul_of_nonneg_left
                  (by linarith [abs_nonneg s.im]) (by positivity)
           _ = _ := by ring
    have hu := (sub_pos.mpr hzσ.2).le
    have hpow := Real.rpow_le_rpow (by positivity : 0≤Real.sqrt q*Real.log q*(|z.im|+2)) hZ hu
    rw [Real.mul_rpow (by norm_num) hH0.le] at hpow
    have htwo : (2:ℝ)^(1-z.re) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by linarith [hzσ.1] : 1-z.re≤1)).trans_eq (Real.rpow_one _)
    have hh := Real.rpow_le_rpow_of_exponent_le hH (show 1-z.re≤1-σ+r by linarith [(abs_le.mp hre).1])
    rw [Real.rpow_add hH0] at hh
    have htot := hpow.trans (mul_le_mul htwo (hh.trans (mul_le_mul_of_nonneg_left hHr (Real.rpow_nonneg hH0.le _)))
      (Real.rpow_nonneg hH0.le _) (by norm_num))
    apply (norm_LFunction_open_strip_polya hq hχ hzσ).trans
    exact (mul_le_mul hcoeff htot (Real.rpow_nonneg (by positivity) _) hD.le).trans_eq (by dsimp [B]; ring)
  have Hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr (differentiable_LFunction_of_ne_one hχ).diffContOnCl hb
  have hrinv : r⁻¹ ≤ (2/c)*Real.log Y := by
    rw [show r⁻¹=(1+Real.log Y)/c by simp [r]]
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hc]
    linarith
  rw [div_eq_mul_inv,←inv_pow] at Hc
  apply Hc.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hrinv k)
    (by dsimp [B]; positivity)).trans_eq ?_)
  dsimp [B,H,Y]
  rw [mul_pow]
  ring

end AnalyticNumberTheory.DirichletLFunctions
