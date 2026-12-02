import AnalyticNumberTheory.DirichletLFunctions.TwoPointZeroExpansion
import AnalyticNumberTheory.DirichletLFunctions.PoissonZeroMass

/-! # Local logarithmic derivatives in a closed ordinate window -/

noncomputable section

open Complex Real Finset

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The finite set of distinct nontrivial zeros whose ordinates are within r of t,
including both ends of the window. -/
def characterZeroWindow (χ : DirichletCharacter ℂ q) (t r : ℝ) : Finset (CriticalStripZerosL χ) :=
  (criticalStripZeroFinset χ (t-r) (t+r)).preimage Subtype.val Subtype.val_injective.injOn

/-- The closed height inequality characterizes membership in the zero window. -/
theorem mem_characterZeroWindow {χ : DirichletCharacter ℂ q} {t r : ℝ} {ρ : CriticalStripZerosL χ} :
    ρ ∈ characterZeroWindow χ t r ↔ |(ρ:ℂ).im-t| ≤ r := by
  rw [characterZeroWindow,Finset.mem_preimage,mem_criticalStripZeroFinset,abs_le]
  constructor
  · rintro ⟨_,_,h₁,h₂,_⟩; constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    exact ⟨ρ.property.1,ρ.property.2.1,by linarith,by linarith,ρ.property.2.2⟩

private theorem pole_error {s z : ℂ} (hz : z.re < 1) (h_ne : s ≠ z) :
    let u : ℂ := 2+(s.im:ℂ)*I
    let d := z.im-s.im
    ‖((s-z)⁻¹-(u-z)⁻¹)-(if |d| ≤ 1 then (s-z)⁻¹ else 0)‖ ≤
      2*(1+|s.re-2|)/(1+d^2) := by
  intro u d
  have hur : u.re=2 := by simp [u]
  have hui : u.im=s.im := by simp [u]
  have hu : 1 ≤ ‖u-z‖ := by
    have h := Complex.re_le_norm (u-z)
    rw [sub_re,hur] at h; linarith
  have hpos := zero_lt_one.trans_le hu
  have hden : 0 < 1+d^2 := by positivity
  have hA := abs_nonneg (s.re-2)
  by_cases h : |d| ≤ 1
  · rw [ite_eq_left h,sub_sub_cancel_left,norm_neg,norm_inv]
    have hd₂ : d^2 ≤ 1 := by
      have hh := pow_le_pow_left₀ (abs_nonneg d) h 2
      simpa using hh
    calc ‖u-z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
         _ ≤ _ := (le_div_iff₀ hden).mpr (by linarith)
  · have hd : 1 < |d| := lt_of_not_ge h
    have hd₂ : 1 ≤ d^2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hd.le 2
      simpa using hh
    have hds : |d| ≤ ‖s-z‖ := by
      simpa only [d,sub_im,abs_sub_comm z.im s.im] using Complex.abs_im_le_norm (s-z)
    have hdu : |d| ≤ ‖u-z‖ := by
      simpa only [d,sub_im,hui,abs_sub_comm z.im s.im] using Complex.abs_im_le_norm (u-z)
    have hp : d^2 ≤ ‖s-z‖*‖u-z‖ := by
      simpa only [←sq,sq_abs] using mul_le_mul hds hdu (abs_nonneg d) (norm_nonneg _)
    have hdiff : ‖u-s‖=|s.re-2| := by
      have he : u-s=((2-s.re:ℝ):ℂ) := by apply Complex.ext <;> simp [hur,hui]
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    rw [ite_eq_right h,sub_zero,inv_sub_inv (sub_ne_zero.mpr h_ne) (norm_pos_iff.mp hpos),
      sub_sub_sub_cancel_right,norm_div,norm_mul,hdiff]
    have hdpos := zero_lt_one.trans_le hd₂
    calc |s.re-2|/(‖s-z‖*‖u-z‖) ≤ |s.re-2|/d^2 := div_le_div_of_nonneg_left hA hdpos hp
         _ ≤ _ := (div_le_div_iff₀ hdpos hden).mpr (by
           nlinarith only [hd₂,hA,mul_nonneg hA (sub_nonneg.mpr hd₂)])

/-- Subtract the poles in the unit ordinate window from the logarithmic derivative
of the completed primitive L-function. Bounds for the derivative on the reference line
and the weighted zero count give an explicit bound for the remainder. -/
theorem norm_logDeriv_characterXi_sub_window (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 2 ≤ q)
    (s : ℂ) (hs : characterXi χ s ≠ 0) :
    ∀ A B : ℝ,
      ‖logDeriv (characterXi χ) (2+(s.im:ℂ)*I)‖ ≤ A →
      (∑' ρ : CriticalStripZerosL χ, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)/(1+((ρ:ℂ).im-s.im)^2)) ≤ B →
      ‖logDeriv (characterXi χ) s - ∑ ρ ∈ characterZeroWindow χ s.im 1,
        (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹‖ ≤ A+2*(1+|s.re-2|)*B := by
  classical
  intro A B hA hB
  let S := characterZeroWindow χ s.im 1
  let u : ℂ := 2+(s.im:ℂ)*I
  let K := 2*(1+|s.re-2|)
  let f (ρ : CriticalStripZerosL χ) := (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)/(1+((ρ:ℂ).im-s.im)^2)
  let g (ρ : CriticalStripZerosL χ) := (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹
  have hu : characterXi χ u ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
    (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl (isPrimitive_ne_one hp hq)) (by simp [u]))
  obtain ⟨C,_,HC⟩ := primitive_zero_ordinate_weight_bound
  have hf : Summable f := (HC hq hp s.im).1
  have hfin : HasSum (fun ρ => if ρ ∈ S then g ρ else 0) (∑ ρ ∈ S, g ρ) := by
    have h := hasSum_sum_of_ne_finset_zero (L:=.unconditional (CriticalStripZerosL χ)) (s:=S)
      (f:=fun ρ => if ρ∈S then g ρ else 0) (fun ρ hρ => ite_eq_right hρ)
    convert h using 1
    exact sum_congr rfl fun ρ hρ => (ite_eq_left hρ).symm
  have hX := (hasSum_characterXi_two_point_poles hp hq hs hu).sub hfin
  have hcmp := hX.norm_le_of_bounded (hf.hasSum.mul_left K) (fun ρ => by
    have hn : s ≠ (ρ:ℂ) := fun he => hs (by
      have hh := (completedLFunction_eq_zero_iff_criticalStrip hp hq _).mpr ρ.property
      simp [he,characterXi,hh])
    have h := pole_error ρ.property.2.1 hn
    have he : (if ρ∈S then g ρ else 0) =
        (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(if |(ρ:ℂ).im-s.im| ≤ 1 then (s-(ρ:ℂ))⁻¹ else 0) := by
      by_cases hm : ρ∈S
      · simp [hm,mem_characterZeroWindow.mp hm,g]
      · simp [hm,show ¬ |(ρ:ℂ).im-s.im|≤1 from fun hh => hm (mem_characterZeroWindow.mpr hh)]
    change ‖(analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*((s-(ρ:ℂ))⁻¹-(u-(ρ:ℂ))⁻¹)-
      (if ρ∈S then g ρ else 0)‖ ≤ K*f ρ
    rw [he,←mul_sub,norm_mul,Complex.norm_natCast]
    convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt χ.LFunction (ρ:ℂ))) using 1
    dsimp [K,f]; ring)
  change ‖logDeriv (characterXi χ) s - ∑ ρ ∈ S, g ρ‖ ≤ A+K*B
  have ht := norm_add_le (logDeriv (characterXi χ) u)
    (logDeriv (characterXi χ) s-logDeriv (characterXi χ) u-∑ ρ ∈ S, g ρ)
  rw [show logDeriv (characterXi χ) u+(logDeriv (characterXi χ) s-logDeriv (characterXi χ) u-
    ∑ ρ ∈ S, g ρ)=logDeriv (characterXi χ) s-∑ ρ ∈ S, g ρ by abel] at ht
  exact ht.trans (add_le_add hA (hcmp.trans (mul_le_mul_of_nonneg_left hB (by dsimp [K]; positivity))))

/-- On every bounded vertical strip, the error after subtracting the closed unit window
costs one conductor-height logarithm, uniformly even arbitrarily close to nontrivial zeros. -/
theorem exists_characterXi_local_zero_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ s : ℂ, characterXi χ s ≠ 0 →
      ‖logDeriv (characterXi χ) s - ∑ ρ ∈ characterZeroWindow χ s.im 1,
        (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹‖ ≤
        C*(1+|s.re-2|)*Real.log ((q:ℝ)*(|s.im|+2)) := by
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_characterXi_two_le
  obtain ⟨B,hB,HB⟩ := primitive_zero_ordinate_weight_bound
  refine ⟨A+2*B,by positivity,?_⟩
  intro q _ hq χ hp s hs
  let Y := Real.log ((q:ℝ)*(|s.im|+2))
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hY : 0 ≤ Y := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith [abs_nonneg s.im]))
  have hh := norm_logDeriv_characterXi_sub_window χ hp hq s hs (A*Y) (B*Y) (HA hq hp s.im) (HB hq hp s.im).2
  refine hh.trans ?_
  change _ ≤ (A+2*B)*(1+|s.re-2|)*Y
  nlinarith only [mul_nonneg (mul_nonneg hA.le (abs_nonneg (s.re-2))) hY]

end AnalyticNumberTheory.DirichletLFunctions
