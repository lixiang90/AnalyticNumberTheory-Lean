import AnalyticNumberTheory.DirichletLFunctions.StechkinConductorTransfer

/-! # Individual zero contributions in the explicit conductor bound -/

noncomputable section

open Complex Real Finset
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Every actual zero of a nonprincipal ordinary L-function has positive
finite analytic multiplicity. -/
theorem one_le_order_LFunction_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ≠1) {ρ : ℂ} (hρ : χ.LFunction ρ=0) : 1≤analyticOrderNatAt χ.LFunction ρ := by
  have hd := DirichletCharacter.differentiable_LFunction hn
  have h₂ : χ.LFunction 2≠0 := χ.LFunction_ne_zero_of_one_le_re (.inl hn) (by norm_num)
  have ht := analyticOrderAt_ne_top_of_differentiable_ne_zero hd (fun h => h₂ (congrFun h 2)) ρ
  have hm := (hd.analyticAt ρ).analyticOrderAt_ne_zero.mpr hρ
  apply Nat.pos_of_ne_zero
  intro h
  have h' := Nat.cast_analyticOrderNatAt ht
  rw [h,ENat.natCast_zero] at h'
  exact hm h'.symm

/-- In the half-plane of absolute convergence the real part of −L'/L may
retain one specified zero, or none, with the improved coefficient of log(q(|t|+2)).
At the zero's own height the retained pole is exactly 1/(σ−β). -/
theorem stechkin_logDeriv_zero_or_single :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ≠1 →
      (∀ {s : ℂ}, 1<s.re → -(logDeriv χ.LFunction s).re≤
        stechkinLogCoefficient*Real.log ((q:ℝ)*(|s.im|+2))+2*Real.log (Real.log ((q:ℝ)+2))+C) ∧
      (∀ {ρ : ℂ}, ρ∈CriticalStripZerosL χ → ∀ {σ : ℝ}, 1<σ →
        -(logDeriv χ.LFunction ((σ:ℂ)+(ρ.im:ℂ)*I)).re≤
          stechkinLogCoefficient*Real.log ((q:ℝ)*(|ρ.im|+2))-1/(σ-ρ.re)+
            2*Real.log (Real.log ((q:ℝ)+2))+C) := by
  obtain ⟨C,hC,H⟩ := stechkin_neg_re_logDeriv_conductor
  refine ⟨C+4,by positivity,fun {q} _ {χ} hn => ?_⟩
  have hcond : (χ.conductor:ℝ)≤q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hf : 0<(χ.conductor:ℝ) := by exact_mod_cast conductor_pos χ
  have hα : 0≤stechkinLogCoefficient := by
    change 0≤(1-1/Real.sqrt 5)/2
    have h : 1/Real.sqrt 5≤1 := (div_le_iff₀ (by positivity)).mpr (by norm_num)
    linarith
  have hlog (t : ℝ) := mul_le_mul_of_nonneg_left
    (Real.log_le_log (mul_pos hf (show 0 < |t|+2 by positivity))
      (mul_le_mul_of_nonneg_right hcond (show 0 ≤ |t|+2 by positivity))) hα
  constructor
  · intro s hs
    have h := H hn hs ∅ (fun _ => 0) (by simp)
    simp only [sum_empty,sub_zero,mul_zero,add_zero] at h
    linarith only [h,hlog s.im]
  · intro ρ hρ σ hs
    let r : CriticalStripZerosL χ := ⟨ρ,hρ⟩
    let s : ℂ := (σ:ℂ)+(ρ.im:ℂ)*I
    have hr : 1<s.re := by simpa [s] using hs
    have h := H hn hr {r} (fun _ => 1) (fun ν hν => one_le_order_LFunction_zero hn ν.property.2.2)
    have he : s-ρ=((σ-ρ.re:ℝ):ℂ) := by apply Complex.ext <;> simp [s]
    have hp : ((s-(r:ℂ))⁻¹).re=1/(σ-ρ.re) := by
      change ((s-ρ)⁻¹).re=_
      rw [he,←Complex.ofReal_inv,Complex.ofReal_re,one_div]
    simp only [sum_singleton,Nat.cast_one,one_mul,hp,mul_one] at h
    rw [show s.im=ρ.im by simp [s]] at h
    change -(logDeriv χ.LFunction s).re ≤ _
    linarith only [h,hlog ρ.im]

end AnalyticNumberTheory.DirichletLFunctions
