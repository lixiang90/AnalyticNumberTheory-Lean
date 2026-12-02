import AnalyticNumberTheory.DirichletLFunctions.StechkinIndividualZeros
import AnalyticNumberTheory.DirichletLFunctions.TrigonometricLogDerivatives

/-! # A quantitative inequality at a zero of a complex character -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- For a complex character, the nonprincipal square allows the improved
conductor coefficient on both shifted lines. All errors outside the leading
coefficient are O(1+log log(q+2)), uniformly in the ordinate of the zero. -/
theorem complex_character_zero_pole_inequality :
    ∃ B : ℝ, 0<B ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, IsComplexChar χ →
      ∀ {ρ : ℂ}, ρ∈CriticalStripZerosL χ → ∀ {σ : ℝ}, 1<σ → σ≤2 →
      (2*Real.sqrt 2)/(σ-ρ.re)≤2/(σ-1)+(2*Real.sqrt 2+1)*stechkinLogCoefficient*
        Real.log ((q:ℝ)*(|ρ.im|+2))+B*(1+Real.log (Real.log ((q:ℝ)+2))) := by
  obtain ⟨C,hC,H⟩ := stechkin_logDeriv_zero_or_single
  obtain ⟨D,hD,J⟩ := norm_logDeriv_LFunction_re_gt_one_le
  let a := 2*Real.sqrt 2
  have ha : 0<a := by dsimp [a]; positivity
  let α := stechkinLogCoefficient
  have hα : 0≤α := by
    have h : 1/Real.sqrt 5≤1 := (div_le_iff₀ (by positivity)).mpr (by norm_num)
    change 0≤(1-1/Real.sqrt 5)/2; linarith
  have hlog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  let K := 2*D+(a+1)*C+α*Real.log 2
  have hK : 0≤K := by dsimp only [K]; positivity
  let B := K+2*(a+1)
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro q _ χ hχ ρ hρ σ hσ hσ'
  have hχ₂ : χ^2≠1 := hχ
  have hn : χ≠1 := fun h => hχ₂ (by simp [h])
  let t := ρ.im
  let s := (σ:ℂ)+(t:ℂ)*I
  let s₂ := (σ:ℂ)+((2*t:ℝ):ℂ)*I
  let E := Real.log (Real.log ((q:ℝ)+2))
  let L := Real.log ((q:ℝ)*(|t|+2))
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hE : 0≤E := Real.log_nonneg ((Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9]))
  have htr := two_sqrt_eight_one_neg_logDeriv_nonneg χ hσ t
  change 0≤2*(-(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ:ℂ)).re)+
    a*(-(logDeriv χ.LFunction s).re)+(-(logDeriv (χ^2).LFunction s₂).re) at htr
  have hbase := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (J (1 : DirichletCharacter ℂ q) (σ:ℂ) (by simpa using hσ) (by simpa using hσ')))
  have h₁ := (H hn).2 hρ hσ
  change -(logDeriv χ.LFunction s).re ≤ α*L-1/(σ-ρ.re)+2*E+C at h₁
  have h₂ := (H hχ₂).1 (s:=s₂) (by simpa [s₂] using hσ)
  have hi : s₂.im=2*t := by simp [s₂]
  rw [hi] at h₂
  have hlog : Real.log ((q:ℝ)*(|2*t|+2))≤L+Real.log 2 := by
    rw [show L=Real.log ((q:ℝ)*(|t|+2)) from rfl,←Real.log_mul (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith
  change -(logDeriv (χ^2).LFunction s₂).re ≤ α*Real.log ((q:ℝ)*(|2*t|+2))+2*E+C at h₂
  have hmain : a/(σ-ρ.re)≤2/(σ-1)+(a+1)*α*L+K+2*(a+1)*E := by
    dsimp only [K]
    change -(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ:ℂ)).re≤1/(σ-1)+D at hbase
    have hχ₁ := mul_le_mul_of_nonneg_left h₁ ha.le
    have hαlog := mul_le_mul_of_nonneg_left hlog hα
    simp only [div_eq_mul_inv,one_mul] at hbase hχ₁ ⊢
    linarith only [htr,hbase,hχ₁,h₂,hαlog]
  change a/(σ-ρ.re)≤2/(σ-1)+(a+1)*α*L+B*(1+E)
  dsimp only [B]
  linarith only [hmain,mul_nonneg hK hE,ha]

end AnalyticNumberTheory.DirichletLFunctions
