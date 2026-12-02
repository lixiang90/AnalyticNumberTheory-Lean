import AnalyticNumberTheory.DirichletLFunctions.SubcriticalCharacterGrowth
import AnalyticNumberTheory.DirichletLFunctions.ZeroExpansion
import AnalyticNumberTheory.AnalyticTools.Gamma.GaussianRatios

/-! # Modulus and height dependence on a fixed line of the open critical strip -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

private theorem gamma_ratio_open_line {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, s.re = σ →
      ‖Complex.Gammaℝ (1-s+j)‖/‖Complex.Gammaℝ (s+j)‖ ≤ K*(1+|s.im|)^(1/2-σ) := by
  have hj := Nat.cast_nonneg (α:=ℝ) j
  obtain ⟨c,_,hc,_,HC⟩ := norm_GammaReal_vertical_profile (by linarith [hσ.1] : 0<σ+j)
  obtain ⟨_,B,_,hB,HB⟩ := norm_GammaReal_vertical_profile (by linarith [hσ.2] : 0<1-σ+j)
  refine ⟨B/c,by positivity,?_⟩
  intro s hs
  have hnum : (((1-σ+j:ℝ):ℂ)+((-s.im:ℝ):ℂ)*I) = 1-s+j := by
    apply Complex.ext <;> simp [hs]
  have hden : (((σ+j:ℝ):ℂ)+(s.im:ℂ)*I) = s+j := by
    apply Complex.ext <;> simp [hs]
  have h1 := (HB (-s.im)).2
  have h2 := (HC s.im).1
  rw [hnum,abs_neg] at h1
  rw [hden] at h2
  let U := 1+|s.im|
  have hU : 0 < U := by dsimp [U]; positivity
  have hex : 1/2-σ = ((1-σ+j)/2-1/2)-((σ+j)/2-1/2) := by ring
  apply (div_le_div₀ (by positivity) h1 (by positivity) h2).trans_eq
  rw [hex,Real.rpow_sub hU ((1-σ+j)/2-1/2) ((σ+j)/2-1/2)]
  generalize (1+|s.im|)^((1-σ+j)/2-1/2) = V
  have hz := (Real.exp_ne_zero (-(π/4)*|s.im|))
  have hp : (1+|s.im|)^((σ+j)/2-1/2)≠0 := (Real.rpow_pos_of_pos hU _).ne'
  field_simp [hz,hp,hc.ne'] <;> rfl

/-- The modulus of the primitive reflection factor on a fixed interior line is bounded by
a constant times (q(1+|t|))^(1/2−σ), including t=0 and both parities. -/
theorem primitiveLFunction_reflection_open_line {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
      ∀ {s : ℂ}, s.re = σ → ‖χ.LFunction s‖ ≤
        K*((q:ℝ)*(1+|s.im|))^(1/2-σ)*‖(star χ).LFunction (1-s)‖ := by
  obtain ⟨B,hB,HB⟩ := gamma_ratio_open_line hσ 0
  obtain ⟨C,hC,HC⟩ := gamma_ratio_open_line hσ 1
  let K := max B C
  refine ⟨K,hB.trans_le (le_max_left ..),?_⟩
  intro q _ χ hp s hs
  have hw : 0 < (1-s).re := by simp [hs]; linarith [hσ.2]
  have hr : 0 < s.re := hs ▸ hσ.1
  have he := LFunction_one_sub_primitive hp (s := 1-s)
    (Or.inl (by rw [sub_sub_cancel]; intro h; simp [h] at hr))
    (Or.inl (by intro h; rw [h,zero_re] at hw; exact hw.false))
    (gammaFactor_ne_zero_of_re_pos (star χ) hw)
  rw [sub_sub_cancel] at he
  have hrat : ‖Gammaℝ (1-s+(parityExp χ:ℂ))‖/‖Gammaℝ (s+(parityExp χ:ℂ))‖ ≤ K*(1+|s.im|)^(1/2-σ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (parityExp_le_one χ) with h|h
    · rw [h]; exact (HB s hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · rw [h]; exact (HC s hs).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hre : (1-s-1/2).re = 1/2-σ := by simp [hs]; ring
  rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_natCast_cpow_of_pos (NeZero.pos q),
    norm_rootNumber_primitive hp,mul_one,norm_div,gammaFactor_eq_Gammaℝ,gammaFactor_eq_Gammaℝ,
    parityExp_star,hre,Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hrat (by positivity)).trans_eq (by ring)) (norm_nonneg _)

/-- A fixed interior line has conductor power (1−σ)/2. Reflection improves the
logarithm to min(σ,1−σ), and the height exponent is min(1/2,1−σ). -/
theorem norm_primitiveLFunction_open_strip_polya {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ {s : ℂ}, s.re = σ →
      ‖χ.LFunction s‖ ≤ C*(q:ℝ)^((1-σ)/2)*(|s.im|+2)^(min (1/2) (1-σ))*
        (Real.log q)^(min σ (1-σ)) := by
  let A (x : ℝ) := 1+1/(1-x)+4/x
  have ha (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < A x := by dsimp [A]; positivity [hx.1,hx.2]
  have h1 : 1-σ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hσ.2],by linarith [hσ.1]⟩
  obtain ⟨K,hK,HK⟩ := primitiveLFunction_reflection_open_line hσ
  let C := max (A σ) (K*A (1-σ))
  refine ⟨C,(ha σ hσ).trans_le (le_max_left ..),?_⟩
  intro q _ hq χ hp s hs
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hlog := Real.log_nonneg (show 1≤(q:ℝ) by exact_mod_cast (by omega : 1≤q))
  let T := |s.im|+2
  have hT : 0 < T := by dsimp [T]; positivity
  by_cases hh : 1/2 ≤ σ
  · rw [min_eq_right (by linarith : 1-σ≤1/2),min_eq_right (by linarith : 1-σ≤σ)]
    have h := norm_LFunction_open_strip_polya hq (isPrimitive_ne_one hp hq) (s := s) (hs ▸ hσ)
    change ‖χ.LFunction s‖ ≤ A s.re*(Real.sqrt q*Real.log q*T)^(1-s.re) at h
    rw [hs,Real.mul_rpow (by positivity) hT.le,Real.mul_rpow (Real.sqrt_nonneg _) hlog,
      Real.sqrt_eq_rpow,←Real.rpow_mul hq0] at h
    rw [show (1/2:ℝ)*(1-σ)=(1-σ)/2 by ring] at h
    apply h.trans
    change _ ≤ C*(q:ℝ)^((1-σ)/2)*T^(1-σ)*(Real.log q)^(1-σ)
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans_eq (by ring)
  · have hδ : 0 ≤ 1/2-σ := by linarith
    rw [min_eq_left (by linarith : 1/2≤1-σ),min_eq_left (by linarith : σ≤1-σ)]
    have hw : (1-s).re=1-σ := by simp [hs]
    have h := norm_LFunction_open_strip_polya hq (isPrimitive_ne_one (isPrimitive_star hp) hq)
      (s := 1-s) (hw ▸ h1)
    change ‖(star χ).LFunction (1-s)‖ ≤ A (1-s).re*(Real.sqrt q*Real.log q*(|(1-s).im|+2))^(1-(1-s).re) at h
    rw [hw,sub_sub_cancel,sub_im,one_im,zero_sub,abs_neg] at h
    change ‖(star χ).LFunction (1-s)‖ ≤ A (1-σ)*(Real.sqrt q*Real.log q*T)^σ at h
    rw [Real.mul_rpow (by positivity) hT.le,Real.mul_rpow (Real.sqrt_nonneg _) hlog,
      Real.sqrt_eq_rpow,←Real.rpow_mul hq0] at h
    have hb := HK hp hs
    have hcomp : (q:ℝ)*(1+|s.im|) ≤ (q:ℝ)*T := mul_le_mul_of_nonneg_left (by dsimp [T]; linarith) hq0
    have hmain := mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcomp hδ) hK.le)
      h (norm_nonneg _) (mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _))
    rw [Real.mul_rpow hq0 hT.le] at hmain
    have hpowQ : (q:ℝ)^(1/2-σ)*(q:ℝ)^((1/2)*σ)=(q:ℝ)^((1-σ)/2) := by
      rw [←Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q))]; congr 1; ring
    have hpowT : T^(1/2-σ)*T^σ=T^(1/2:ℝ) := by rw [←Real.rpow_add hT,sub_add_cancel]
    apply hb.trans (hmain.trans ?_)
    change _ ≤ C*(q:ℝ)^((1-σ)/2)*T^(1/2:ℝ)*(Real.log q)^σ
    calc _ = K*A (1-σ)*((q:ℝ)^(1/2-σ)*(q:ℝ)^((1/2)*σ))*(T^(1/2-σ)*T^σ)*(Real.log q)^σ := by ring
         _ ≤ _ := by rw [hpowQ,hpowT]; gcongr; exact le_max_right ..

end AnalyticNumberTheory.DirichletLFunctions
