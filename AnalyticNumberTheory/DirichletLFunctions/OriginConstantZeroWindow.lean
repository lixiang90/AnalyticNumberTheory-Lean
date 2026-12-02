import AnalyticNumberTheory.DirichletLFunctions.LogDerivativeAtOrigin
import AnalyticNumberTheory.DirichletLFunctions.GlobalCharacterZeroPoles

/-! # The low zeros in the constant term at the origin -/

noncomputable section

open Complex Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The possibly large part of the finite term bχ comes from the reciprocals of zeros
with |Im ρ|≤1, counted with multiplicity. The remaining error is uniform in the conductor. -/
theorem characterOriginConstant_closed_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ‖characterOriginConstant χ + ∑ ρ ∈ characterZeroWindow χ 0 1,
        (analyticOrderNatAt χ.LFunction (ρ : ℂ) : ℂ)/(ρ : ℂ)‖ ≤ C*Real.log ((q : ℝ)*2) := by
  obtain ⟨A,hA,HA⟩ := exists_characterXi_global_zero_bound
  refine ⟨A+5,by positivity,?_⟩
  intro q _ hq χ hp
  let B := logDeriv (characterXi χ) 0
  let L := Real.log ((q : ℝ)*2)
  let P := ∑ ρ ∈ characterZeroWindow χ 0 1, (analyticOrderNatAt χ.LFunction (ρ : ℂ) : ℂ)/(ρ : ℂ)
  have hX : characterXi χ 0 ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
    (completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq (s:=0) (by simp))
  have hB : ‖B+P‖ ≤ A*L := by
    simpa only [B,P,L,zero_im,zero_sub,inv_neg,mul_neg,sum_neg_distrib,sub_neg_eq_add,norm_zero,
      zero_add,div_eq_mul_inv] using HA hq hp 0 hX
  obtain ⟨hL,hqL,_⟩ := conductor_log_bounds hq (show 0 ≤ (0:ℝ) by norm_num)
  simp only [zero_add] at hL hqL
  change 1 ≤ L at hL
  change Real.log (q : ℝ) ≤ L at hqL
  let d := ((Real.eulerMascheroniConstant : ℂ)+(Real.log Real.pi : ℂ)-(Real.log (q : ℝ) : ℂ))/2
  have hd : ‖d‖ ≤ (1+3+Real.log (q : ℝ))/2 := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
    have hγ : 0 ≤ Real.eulerMascheroniConstant := by linarith [Real.one_half_lt_eulerMascheroniConstant]
    have h := (norm_sub_le ((Real.eulerMascheroniConstant : ℂ)+(Real.log Real.pi : ℂ)) (Real.log (q : ℝ) : ℂ)).trans
      (add_le_add (norm_add_le (Real.eulerMascheroniConstant : ℂ) (Real.log Real.pi : ℂ)) le_rfl)
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hγ,abs_of_nonneg hπ,
      abs_of_nonneg (Real.log_nonneg hq₁)] at h
    dsimp only [d]
    rw [norm_div,Complex.norm_ofNat]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds,Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_lt_four]
  have hk : ‖(parityExp χ : ℂ)*(Real.log 2 : ℂ)‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have hk' : (parityExp χ : ℝ) ≤ 1 := by exact_mod_cast parityExp_le_one χ
    exact (mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) hk').trans (by linarith [Real.log_two_lt_d9])
  change ‖B+d+(parityExp χ : ℂ)*(Real.log 2 : ℂ)+P‖ ≤ (A+5)*L
  rw [show B+d+(parityExp χ : ℂ)*(Real.log 2 : ℂ)+P = (B+P+d)+(parityExp χ : ℂ)*(Real.log 2 : ℂ) by abel]
  apply (norm_add_le _ _).trans
  linarith [norm_add_le (B+P) d]

/-- The same conductor-uniform estimate uses the strict window |Im ρ|<1. At its boundary
the reciprocal has norm at most one and the number of terms costs one conductor logarithm. -/
theorem characterOriginConstant_open_window_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ‖characterOriginConstant χ +
        ∑ ρ ∈ (characterZeroWindow χ 0 1).filter (fun ρ : CriticalStripZerosL χ => |(ρ : ℂ).im| < 1),
          (analyticOrderNatAt χ.LFunction (ρ : ℂ) : ℂ)/(ρ : ℂ)‖ ≤ C*Real.log (q : ℝ) := by
  obtain ⟨A,hA,HA⟩ := characterOriginConstant_closed_window_bound
  obtain ⟨B,hB,HB⟩ := primitive_zero_window_multiplicity
  refine ⟨2*(A+2*B),by positivity,?_⟩
  intro q _ hq χ hp
  let S := characterZeroWindow χ 0 1
  let U := S.filter (fun z : CriticalStripZerosL χ => |(z : ℂ).im| < 1)
  let m (z : CriticalStripZerosL χ) := analyticOrderNatAt χ.LFunction (z : ℂ)
  let f (z : CriticalStripZerosL χ) := (m z : ℂ)/(z : ℂ)
  let L := Real.log ((q : ℝ)*2)
  have hu : U ⊆ S := filter_subset _ _
  have hcount : ∑ z ∈ S, (m z : ℝ) ≤ 2*B*L := by
    convert HB hq hp 0 1 (by norm_num) using 1
    norm_num [S,m,L]
  have hedge : ‖∑ z ∈ S\U, f z‖ ≤ 2*B*L := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g := fun z => (m z : ℝ)) ?_).trans
      ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)).trans hcount)
    intro z hz
    have hi : 1 ≤ |(z : ℂ).im| := le_of_not_gt fun he =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
    dsimp only [f]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_self (by positivity) (hi.trans (Complex.abs_im_le_norm _))
  have hlog : L ≤ 2*Real.log (q : ℝ) := by
    have hq₂ : (2:ℝ) ≤ q := by exact_mod_cast hq
    dsimp only [L]
    rw [Real.log_mul (by positivity) (by norm_num)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hq₂]
  have he : (characterOriginConstant χ + ∑ z ∈ U, f z) =
      (characterOriginConstant χ+∑ z ∈ S,f z)-(∑ z ∈ S\U,f z) := by
    rw [←sum_sdiff hu (f:=f)]; abel
  change ‖characterOriginConstant χ+∑ z ∈ U,f z‖ ≤ _
  rw [he]
  have h₁ : ‖characterOriginConstant χ+∑ z ∈ S,f z‖ ≤ A*L := HA hq hp
  apply (norm_sub_le _ _).trans
  nlinarith only [h₁,hedge,mul_le_mul_of_nonneg_left hlog (show 0 ≤ A+2*B by positivity)]

end AnalyticNumberTheory.DirichletLFunctions
