import AnalyticNumberTheory.DirichletLFunctions.RealZeroExpansion
import AnalyticNumberTheory.AnalyticTools.Gamma.DigammaBounds
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # A uniform Poisson-weighted count of primitive character zeros -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

/-- On the line Re(s)=2 the norm of the logarithmic derivative of the symmetric completion
is bounded above by an absolute multiple of the conductor-height logarithm. -/
theorem norm_logDeriv_characterXi_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ t : ℝ, ‖logDeriv (characterXi χ) (2+(t:ℂ)*I)‖ ≤
        C*Real.log ((q:ℝ)*(|t|+2)) := by
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_LFunction_re_gt_one_le
  refine ⟨A+10,by positivity,?_⟩
  intro q _ hq χ hp t
  let s : ℂ := 2+(t:ℂ)*I
  let w := (s+(parityExp χ:ℂ))/2
  let Y := (q:ℝ)*(|t|+2)
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 := zero_lt_one.trans_le hq1
  have ht : 2 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hY : 4 ≤ Y := by
    dsimp [Y]; nlinarith only [mul_le_mul hq2 ht (by norm_num : (0:ℝ)≤2) hq0.le]
  have hlog : 1 ≤ Real.log Y := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<4) hY
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at he
    norm_num at he
    linarith [Real.log_two_gt_d9]
  have hs : s.re=2 := by simp [s]
  have hsi : s.im=t := by simp [s]
  have hk : (parityExp χ:ℝ) ≤ 1 := by exact_mod_cast parityExp_le_one χ
  have hk0 := Nat.cast_nonneg (α:=ℝ) (parityExp χ)
  have hwre : w.re=(2+(parityExp χ:ℝ))/2 := by simp [w,hs]
  have hw1 : 1 ≤ w.re := by linarith
  have hsn := Complex.norm_le_abs_re_add_abs_im s
  rw [hs,hsi,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsn
  have hw : ‖w‖ ≤ |t|+2 := by
    have hd := norm_add_le s (parityExp χ:ℂ)
    rw [Complex.norm_natCast] at hd
    rw [show ‖w‖=‖s+(parityExp χ:ℂ)‖/2 by simp [w]]
    linarith
  have hψ := norm_digamma_le_log_of_one_le_re hw1
  have hw0 := zero_lt_one.trans_le (hw1.trans (Complex.re_le_norm w))
  have hlogw := Real.log_le_log hw0 (hw.trans (le_mul_of_one_le_left (by positivity : 0≤|t|+2) hq1))
  have hL := HA χ s (by rw [hs]; norm_num) hs.le
  rw [hs] at hL
  norm_num at hL
  have hπ := Real.log_nonneg (by linarith [Real.two_le_pi] : 1≤Real.pi)
  have hqY := Real.log_le_log hq0 (le_mul_of_one_le_right hq0.le (by linarith : 1≤|t|+2))
  have hF := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (s:=s) (.inl (isPrimitive_ne_one hp hq)) (by linarith)
  have hn := isPrimitive_ne_one hp hq
  have hLs := χ.LFunction_ne_zero_of_one_le_re (s:=s) (.inl hn) (by linarith)
  have he := logDeriv_characterXi hn hF
  rw [logDeriv_completedLFunction_eq_add_gammaFactor χ hq (.inl hn) hLs
    (gammaFactor_ne_zero_of_re_pos χ (by linarith))] at he
  change ‖logDeriv (characterXi χ) s‖ ≤ (A+10)*Real.log Y
  change Real.log ‖w‖ ≤ Real.log Y at hlogw
  change Real.log (q:ℝ) ≤ Real.log Y at hqY
  have hpib := Real.log_le_sub_one_of_pos Real.pi_pos
  have hlogq := Real.log_nonneg hq1
  let X : ℂ := (Real.log (q:ℝ):ℂ)/2
  let P : ℂ := -(1/2:ℂ)*(Real.log Real.pi:ℂ)
  let W : ℂ := (1/2:ℂ)*AnalyticTools.Gamma.digamma w
  have hX : ‖X‖=Real.log (q:ℝ)/2 := by
    dsimp only [X]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlogq]
    norm_num
  have hP : ‖P‖=Real.log Real.pi/2 := by simp [P,abs_of_nonneg hπ]; ring
  have hW : ‖W‖=‖AnalyticTools.Gamma.digamma w‖/2 := by simp [W]; ring
  change logDeriv (characterXi χ) s=X+(logDeriv χ.LFunction s+(P+W)) at he
  rw [he]
  have b₁ := norm_add_le X (logDeriv χ.LFunction s+(P+W))
  have b₂ := norm_add_le (logDeriv χ.LFunction s) (P+W)
  have b₃ := norm_add_le P W
  rw [hX] at b₁
  rw [hP,hW] at b₃
  nlinarith only [b₁,b₂,b₃,hψ,hL,hlogw,hqY,hpib,hlog,Real.pi_lt_four,
    mul_nonneg hA.le (sub_nonneg.mpr hlog)]

/-- The sum of m(ρ)/(1+(Im(ρ)−T)^2) is absolutely convergent and O(log(q(|T|+2))),
uniformly for every primitive character of modulus at least two and all real heights. -/
theorem primitive_zero_ordinate_weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ t : ℝ,
      let f := fun ρ : CriticalStripZerosL χ => (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)/(1+((ρ:ℂ).im-t)^2)
      Summable f ∧ (∑' ρ, f ρ) ≤ C*Real.log ((q:ℝ)*(|t|+2)) := by
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_characterXi_two_le
  refine ⟨4*A,by positivity,?_⟩
  intro q _ hq χ hp t f
  let s : ℂ := 2+(t:ℂ)*I
  let g := fun ρ : CriticalStripZerosL χ => (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)*((s-(ρ:ℂ))⁻¹).re
  have hr : s.re=2 := by simp [s]
  have hi : s.im=t := by simp [s]
  have hF := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (s:=s) (.inl (isPrimitive_ne_one hp hq)) (by linarith)
  have hX : characterXi χ s ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))) hF
  have hg : HasSum g (logDeriv (characterXi χ) s).re := hasSum_re_logDeriv_characterXi hp hq hX
  have hcmp (ρ : CriticalStripZerosL χ) : f ρ ≤ 4*g ρ := by
    let a := 2-(ρ:ℂ).re
    let u := t-(ρ:ℂ).im
    have ha : 1 ≤ a := by dsimp [a]; linarith [ρ.property.2.1]
    have ha2 : a ≤ 2 := by dsimp [a]; linarith [ρ.property.1]
    have hz : ((s-(ρ:ℂ))⁻¹).re = a/(a^2+u^2) := by
      simp only [Complex.inv_re,Complex.normSq_apply,sub_re,sub_im,hr,hi,a,u,pow_two]
    have hden : 0 < a^2+u^2 := by positivity [zero_lt_one.trans_le ha]
    have ha4 : a^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha2) (show 0≤2+a by linarith)]
    have hw : 1/(1+u^2) ≤ 4*(a/(a^2+u^2)) := by
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hden]
      nlinarith only [ha4,mul_le_mul_of_nonneg_right ha (show 0≤1+u^2 by positivity),sq_nonneg u]
    dsimp only [f,g]
    rw [hz,show ((ρ:ℂ).im-t)^2=u^2 by dsimp [u]; ring]
    convert mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt χ.LFunction (ρ:ℂ))) using 1 <;> ring
  have hmaj := hg.summable.mul_left 4
  have hf : Summable f := Summable.of_nonneg_of_le (fun ρ => by dsimp [f]; positivity) hcmp hmaj
  refine ⟨hf,(hf.tsum_le_tsum hcmp hmaj).trans ?_⟩
  rw [tsum_mul_left,hg.tsum_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (HA hq hp t)) (by norm_num)

end AnalyticNumberTheory.DirichletLFunctions
