import AnalyticNumberTheory.PrimeDistribution.ConcentratedDilationWeights

/-! # A prefix-mass hypothesis does not control mean dilated progression errors -/

noncomputable section
open Finset Filter Real Asymptotics
open scoped Topology Classical
namespace AnalyticNumberTheory.PrimeDistribution

/-- For any fixed logarithmic exponent the square-root level eventually
contains all moduli up to three times the cube root. -/
theorem cube_root_moduli_below_log_level (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 3*x^(1/3 : ℝ) ≤ sqrt x/(log x)^B := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/6)).bound
    (by norm_num : (0:ℝ)<1/3),eventually_gt_atTop (1:ℝ)] with x hx hx₁
  have hx₀ := zero_lt_one.trans hx₁
  have hL := log_pos hx₁
  have hlog : (log x)^B ≤ 1/3*x^(1/6 : ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_pos_of_pos hx₀ _).le,
      abs_of_nonneg (rpow_pos_of_pos hL _).le] using hx
  apply (le_div_iff₀ (rpow_pos_of_pos hL _)).mpr
  calc
    3*x^(1/3 : ℝ)*(log x)^B ≤ 3*x^(1/3 : ℝ)*(1/3*x^(1/6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = x^(1/3 : ℝ)*x^(1/6 : ℝ) := by ring
    _ = sqrt x := by rw [←rpow_add hx₀,sqrt_eq_rpow];norm_num

/-- At arbitrarily large x, a single fixed family of nonnegative weights
with prefix mass ≤ u violates even a linear mean bound at every logarithmic
square-root cutoff. The dilation cutoff is floor(x^(3/4)), and one endpoint
works simultaneously for all the moduli. -/
theorem concentrated_dilation_exceeds_linear (B C X₀ : ℝ) :
    ∃ x y : ℝ, ∃ l : ℕ → ℕ, max 4 X₀ ≤ x ∧ y ∈ Set.Icc 0 x ∧ (∀ q, (l q).Coprime q) ∧
      let T := ⌊x^(3/4 : ℝ)⌋₊
      C*x < ∑ q ∈ Icc 1 ⌊sqrt x/(log x)^B⌋₊, weightedDilatedPsiError (singleDilationWeight T) T y q (l q) := by
  obtain ⟨X,H⟩ := eventually_atTop.mp (cube_root_moduli_below_log_level B)
  let Z := max (max 4 X₀) (max X (2*C/log 2))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt Z (by norm_num : (1 : ℝ)<2)
  let u : ℕ := 2^k
  let a : ℕ := u^9
  let M : ℕ := u^4
  let x := (u : ℝ)^12
  have hz : Z < (u : ℝ) := by simpa only [u,Nat.cast_pow,Nat.cast_ofNat] using hk
  have hxstart : max 4 X₀ ≤ (u : ℝ) := (le_max_left ..).trans hz.le
  have hu : 1 ≤ (u : ℝ) := by linarith only [le_max_left (4 : ℝ) X₀,hxstart]
  have hxpos : 0 < x := pow_pos (zero_lt_one.trans_le hu) _
  have hux : (u : ℝ) ≤ x := by simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1≤12)
  have hX : X ≤ x := ((le_max_left X _).trans (le_max_right ..)).trans (hz.le.trans hux)
  have hp (r : ℝ) (j : ℕ) (hr : 12*r=j) : x^r=((u^j : ℕ) : ℝ) := by
    change ((u : ℝ)^12)^r = ((u^j : ℕ) : ℝ)
    rw [Nat.cast_pow u j,←rpow_natCast (u : ℝ) 12,←rpow_mul (zero_le_one.trans hu)]
    rw [show (12 : ℕ)=(12 : ℝ) by norm_num,hr,rpow_natCast]
  have hT : ⌊x^(3/4:ℝ)⌋₊ = a := by rw [hp _ 9 (by norm_num),Nat.floor_natCast]
  have hM : x^(1/3:ℝ) = (M : ℝ) := hp _ 4 (by norm_num)
  have hM₁ : (1 : ℝ) ≤ M := by simpa only [M,Nat.cast_pow] using one_le_pow₀ hu (n:=4)
  have hD : 2*M+1 ≤ ⌊sqrt x/(log x)^B⌋₊ := by
    apply Nat.le_floor
    have h := H x hX
    rw [hM] at h
    push_cast;linarith only [h,hM₁]
  have haeq : 2^(k*9)=a := pow_mul 2 k 9
  have hc := concentrated_dilation_mean_lower (k*9) M _ hD
  dsimp only at hc
  rw [haeq] at hc
  have h₂ : 2 ≤ (u : ℝ)^3 := by
    have h := pow_le_pow_right₀ hu (by decide : 1≤3)
    rw [pow_one] at h
    linarith only [hxstart,le_max_left (4 : ℝ) X₀,h]
  have hy : 2*(a : ℝ) ≤ x := by
    dsimp only [a,x];push_cast
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤(u:ℝ)^9)).trans_eq (by ring)
  refine ⟨x,2*(a:ℝ),doubleDilationClass a,hxstart.trans hux,⟨by positivity,hy⟩,
    fun q => haeq ▸ doubleDilationClass_coprime (k*9) q,?_⟩
  dsimp only
  rw [hT]
  apply lt_of_lt_of_le _ hc
  have hcoef : 2*C/log 2 < (u : ℝ) := ((le_max_right X _).trans (le_max_right ..)).trans_lt hz
  have hstrict := mul_lt_mul_of_pos_right ((div_lt_iff₀ (log_pos one_lt_two)).mp hcoef) hxpos
  dsimp only [M,a,x] at hstrict ⊢
  push_cast
  linarith only [hstrict]

/-- No choice of logarithmic cutoff or implied constant gives a
nonnegative logarithmic saving for this prefix-bounded family. -/
theorem concentrated_dilation_no_log_saving (A : ℝ) (hA : 0 ≤ A) :
    ¬ ∃ B C X₀ : ℝ, 0 < C ∧ ∀ (x y : ℝ) (l : ℕ → ℕ), max 4 X₀ ≤ x → y ∈ Set.Icc 0 x →
      (∀ q, (l q).Coprime q) →
      let T := ⌊x^(3/4 : ℝ)⌋₊
      (∑ q ∈ Icc 1 ⌊sqrt x/(log x)^B⌋₊, weightedDilatedPsiError (singleDilationWeight T) T y q (l q)) ≤
        C*x/(log x)^A := by
  rintro ⟨B,C,X₀,hC,H⟩
  obtain ⟨x,y,l,hx,hy,hl,hbad⟩ := concentrated_dilation_exceeds_linear B C X₀
  have hx₄ := (le_max_left (4 : ℝ) X₀).trans hx
  have hL : 1 ≤ log x := (le_log_iff_exp_le (by linarith : 0<x)).mpr (exp_one_lt_three.le.trans (by linarith))
  exact (not_lt_of_ge ((H x y l hx hy hl).trans (div_le_self (mul_nonneg hC.le (by linarith))
    (one_le_rpow hL hA)))) hbad

end AnalyticNumberTheory.PrimeDistribution
