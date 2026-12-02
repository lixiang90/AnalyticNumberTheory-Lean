import AnalyticNumberTheory.DirichletLFunctions.GoldfeldContour
import AnalyticNumberTheory.DirichletLFunctions.FourCharacterGrowth

/-! # Absolute convergence and the error on the shifted Goldfeld contour -/

noncomputable section
open Complex Real Set MeasureTheory Filter
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.DirichletLFunctions

private theorem quadratic_majorant {a b u y Y N v p M : ℝ} (ha : a≤b*u) (hy : y≤Y)
    (hb : 0≤b) (hu : 0<u) (hy₀ : 0≤y) (hv : 0<v) (hp : 0<p) (hN : 0≤N)
    (hker : p*(u*v)≤M*N) : a*y/N≤(M*b*Y/p)/v := by
  have hN' : 0<N := lt_of_le_of_ne hN fun he => by
    rw [←he,mul_zero] at hker
    exact (not_le.mpr (mul_pos hp (mul_pos hu hv))) hker
  calc
    _ ≤ b*u*Y/N := div_le_div_of_nonneg_right (mul_le_mul ha hy hy₀ (mul_nonneg hb hu.le)) hN
    _ ≤ _ := by
      rw [le_div_iff₀ hv,div_mul_eq_mul_div,div_le_iff₀ hN',div_mul_eq_mul_div,le_div_iff₀ hp]
      calc b*u*Y*v*p = (b*Y)*(p*(u*v)) := by ring
           _ ≤ (b*Y)*(M*N) := mul_le_mul_of_nonneg_left hker (mul_nonneg hb (hy₀.trans hy))
           _ = _ := by ring

private theorem continuous_left_integrand {m n : ℕ} [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (hχ : χ≠1) (hψ : ψ≠1)
    (hη : characterProduct ℂ m n (χ,ψ)≠1) {β x : ℝ} (hβ : 0<β) (hβ' : β<1) (hx : 0<x) :
    Continuous (fun t : ℝ => goldfeldQuarticIntegrand χ ψ β x ((-β:ℝ)+t*I)) := by
  let w (t : ℝ) : ℂ := ((-β:ℝ):ℂ)+t*I
  let s (t : ℝ) : ℂ := (β:ℂ)+w t
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hs : Continuous s := continuous_const.add hw
  have hre (t : ℝ) : (s t).re=0 := by simp [s,w]
  have hζ : Continuous (fun t : ℝ => riemannZeta (s t)) := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_riemannZeta (by intro he; have hh := hre t; rw [he] at hh; norm_num at hh)).continuousAt.comp hs.continuousAt
  have hA := (((DirichletCharacter.differentiable_LFunction hχ).continuous.comp hs).mul
    ((DirichletCharacter.differentiable_LFunction hψ).continuous.comp hs)).mul
    ((DirichletCharacter.differentiable_LFunction hη).continuous.comp hs)
  have hpow : Continuous (fun t : ℝ => (x:ℂ)^(w t)) :=
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuous.comp hw
  have hden : Continuous (fun t => rieszDenom 4 (w t)) := by
    simp only [rieszDenom_four_eq,quarticRieszTail]; fun_prop
  apply (((hζ.mul hA).mul hpow).div hden)
  intro t
  rw [rieszDenom_four_eq]
  have hh : (w t).re = -β := by simp [w]
  apply mul_ne_zero _ (quarticRieszTail_ne_zero (by rw [hh]; linarith))
  intro he; rw [he] at hh; simp at hh; linarith

/-- Above height four the integrand is uniformly dominated by a constant times
(1+t²)⁻¹ throughout the strip used in the contour shift. -/
theorem goldfeld_quartic_strip_tail {m n : ℕ} [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (hχ : χ≠1) (hψ : ψ≠1)
    (hη : characterProduct ℂ m n (χ,ψ)≠1) {β x : ℝ} (hx : 1≤x) :
    ∃ D : ℝ, 0<D ∧ ∀ u∈Icc (-β) 2, ∀ t : ℝ, 4≤|t| →
      ‖goldfeldQuarticIntegrand χ ψ β x ((u:ℂ)+t*I)‖≤D/(1+t^2) := by
  obtain ⟨B,hB,H⟩ := fourCharacterLProduct_growth (ε:=1) (by norm_num)
  let A := B*((m:ℝ)*n)^(1+(1:ℝ))
  have hA : 0<A := mul_pos hB (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n))) _)
  have hx₀ := zero_lt_one.trans_le hx
  refine ⟨54*A*x^2,by positivity,?_⟩
  intro u hu t ht
  let w : ℂ := (u:ℂ)+t*I
  have hr : w.re=u := by simp [w]
  have hi : w.im=t := by simp [w]
  have hs : ((β:ℂ)+w).im=t := by simp [w]
  have hf := H hχ hψ hη (s:=(β:ℂ)+w) (by rw [add_re,ofReal_re,hr]; linarith [hu.1]) (Or.inl (hs ▸ ht))
  rw [hs] at hf
  have hy : ‖(x:ℂ)^w‖≤x^2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx),hr,←Real.rpow_natCast x 2]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa only [Nat.cast_ofNat] using hu.2)
  have hk := quartic_riesz_high_factor_bound (w:=w) (by rw [hi]; linarith)
  rw [hi] at hk
  change ‖fourCharacterLProduct χ ψ ((β:ℂ)+w)*(x:ℂ)^w/rieszDenom 4 w‖≤_
  rw [norm_div,norm_mul]
  simpa only [div_one] using quadratic_majorant (b:=A) hf hy hA.le (by positivity) (norm_nonneg _) (by positivity)
    (by norm_num : (0:ℝ)<1) (norm_nonneg (rieszDenom 4 w)) (by simpa only [one_mul] using hk)

/-- The shifted integral is absolutely convergent. After division by 2π its
norm is at most Cε (mn)^(1+ε) / ((1−β) x^β), uniformly for 1/2 ≤ β < 1. -/
theorem goldfeld_quartic_left_error {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} [NeZero m] [NeZero n]
      {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n}, χ≠1 → ψ≠1 →
      characterProduct ℂ m n (χ,ψ)≠1 → ∀ {β x : ℝ}, 1/2≤β → β<1 → 0<x →
      let line := fun t : ℝ => goldfeldQuarticIntegrand χ ψ β x ((-β:ℝ)+t*I)
      Integrable line ∧ ‖(∫ t : ℝ, line t)/(2*(π:ℂ))‖≤C*((m:ℝ)*n)^(1+ε)/((1-β)*x^β) := by
  obtain ⟨B,hB,H⟩ := fourCharacterLProduct_growth hε
  refine ⟨54*B,by positivity,?_⟩
  intro m n _ _ χ ψ hχ hψ hη β x hβ hβ' hx line
  let A := B*((m:ℝ)*n)^(1+ε)
  let D := 108*A*x^(-β)/(1-β)
  have hA : 0<A := mul_pos hB (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n))) _)
  have hp := sub_pos.mpr hβ'
  have hb (t : ℝ) : ‖line t‖≤D*(1+t^2)⁻¹ := by
    let w : ℂ := ((-β:ℝ):ℂ)+t*I
    have hr : w.re = -β := by simp [w]
    have hs : ((β:ℂ)+w).re=0 := by simp [w]
    have hi : ((β:ℂ)+w).im=t := by simp [w]
    have hf := H hχ hψ hη (s:=(β:ℂ)+w) hs.ge (Or.inr hs)
    rw [hi] at hf
    have hy : ‖(x:ℂ)^w‖=x^(-β) := by rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,hr]
    have hk := quartic_riesz_left_factor_bound hβ hβ' t
    change ‖fourCharacterLProduct χ ψ ((β:ℂ)+w)*(x:ℂ)^w/rieszDenom 4 w‖ ≤ D*(1+t^2)⁻¹
    rw [norm_div,norm_mul,←div_eq_mul_inv]
    exact quadratic_majorant (b:=A) hf hy.le hA.le (by positivity) (norm_nonneg _) (by positivity) hp (norm_nonneg _) hk
  have hci := continuous_left_integrand hχ hψ hη (by linarith only [hβ]) hβ' hx
  have hint := integrable_inv_one_add_sq.const_mul D
  refine ⟨hint.mono' hci.aestronglyMeasurable (Eventually.of_forall hb),?_⟩
  have hi := norm_integral_le_of_norm_le hint (Eventually.of_forall hb)
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hi
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  norm_num only [Complex.norm_ofNat]
  calc _ ≤ (D*π)/(2*π) := div_le_div_of_nonneg_right hi (by positivity)
       _ = _ := by dsimp [D,A]; rw [Real.rpow_neg hx.le]; field_simp [Real.pi_ne_zero,hp.ne',(Real.rpow_pos_of_pos hx β).ne']; ring

end AnalyticNumberTheory.DirichletLFunctions
