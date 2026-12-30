import AnalyticNumberTheory.SieveMethods.TwoResidueErrors
import AnalyticNumberTheory.SieveMethods.TwoResidueLowerSieve

/-! # A positive lower bound at the eighth-root cutoff -/

noncomputable section
open Finset Filter Real
namespace AnalyticNumberTheory.SieveMethods

/-- Below exponent eight, the cost Y(1+log Y) at Y=z^β, even with a
single additional endpoint, is negligible on the scale z⁸/(log z)². -/
theorem eventually_brun_level_error_small {β c : ℝ} (hβ : 0 < β) (hβ₈ : β < 8) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop, z^β*(1+Real.log (z^β))+1 ≤ c*z^8/(Real.log z)^2 := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (sub_pos.mpr hβ₈)).bound
    (by positivity : 0 < c/10)
  filter_upwards [hsmall,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with z h hz hl
  have hz₀ : 0 < z := by linarith
  have hl₀ : 0 < Real.log z := by linarith
  have hY : 1 ≤ z^β := Real.one_le_rpow hz hβ.le
  have hlog : (Real.log z)^3 ≤ c/10*z^((8:ℝ)-β) := by
    simpa only [Real.rpow_ofNat,Real.norm_of_nonneg (pow_nonneg hl₀.le 3),
      Real.norm_of_nonneg (Real.rpow_nonneg hz₀.le _)] using h
  rw [Real.log_rpow hz₀, le_div_iff₀ (sq_pos_of_pos hl₀)]
  calc
    _ ≤ (z^β*(10*Real.log z))*(Real.log z)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h₁ : 1+β*Real.log z+1 ≤ 10*Real.log z := by
        nlinarith only [hl,mul_le_mul_of_nonneg_right hβ₈.le hl₀.le]
      linarith only [hY,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ z^β)]
    _ = 10*z^β*(Real.log z)^3 := by ring
    _ ≤ 10*z^β*(c/10*z^((8:ℝ)-β)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = c*z^8 := by
      rw [show 10*z^β*(c/10*z^((8:ℝ)-β)) = c*(z^β*z^((8:ℝ)-β)) by ring,
        ←Real.rpow_add hz₀,show β + ((8:ℝ)-β) = 8 by ring,Real.rpow_ofNat]

/-- A sieve of mass N and two-residue local bounds retains at least
1+cN/log²(2N) elements at the eighth root of 2N. All constants and the
threshold for N are uniform in the sequence. -/
theorem exists_brun_eighth_root_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ s : SieveData, s.X = (N:ℝ) →
      s.prodPrimes = primeProd →
      (∀ p : ℕ, p.Prime → s.omega p ≤ twinOmega p) →
      (∀ d : ℕ, Squarefree d → |s.rem d| ≤ (2:ℝ)^d.primeFactors.card) →
      1+c*N/(Real.log (2*N))^2 ≤
        (siftedCount s.A primeProd ((2*(N:ℝ))^((8:ℝ)⁻¹)) : ℝ) := by
  obtain ⟨a,β,ha,hβ,hβ₈,H⟩ := exists_brun_lower_two_residues
  have hlim : Tendsto (fun N : ℕ => (2*(N:ℝ))^((8:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<8⁻¹)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [hlim.eventually H,hlim.eventually
    (eventually_brun_level_error_small hβ hβ₈ (by positivity : 0 < a/4)),
    hlim.eventually_gt_atTop 1] with N hmain herr hz
  intro s hX hp hω hrem
  let z := (2*(N:ℝ))^((8:ℝ)⁻¹)
  have hz₁ : 1 < z := hz
  have hpow : z^8 = 2*(N:ℝ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (by positivity : 0 ≤ 2*(N:ℝ)) (by norm_num : (8:ℕ) ≠ 0)
  have hpz : ∀ p∈(s.prodPrimes z).primeFactors, (p:ℝ) ≤ z := by
    rw [hp,primeFactors_primeProd]
    exact fun p h => (mem_primeFinset_iff.mp h).2
  have hcount := hmain s (by rw [hX]; positivity) hpz hω
  have hsum := sum_abs_two_residue_rem_le s z (Real.one_le_rpow hz₁.le hβ.le) hrem
  have hlog : Real.log (2*(N:ℝ)) = 8*Real.log z := by rw [← hpow,Real.log_pow]; norm_num
  have hlog₀ := Real.log_pos hz₁
  have hcompare : a/2*(N:ℝ)/(Real.log (2*N))^2 ≤ a/2*N/(Real.log z)^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hlog]
    nlinarith [sq_nonneg (Real.log z)]
  change z^β*(1+Real.log (z^β))+1 ≤ a/4*z^8/(Real.log z)^2 at herr
  rw [hpow] at herr
  rw [hX] at hcount
  rw [← hp]
  apply le_trans _ hcount
  change 1+a/2*(N:ℝ)/(Real.log (2*N))^2 ≤ a*N/(Real.log z)^2 - _
  rw [le_sub_iff_add_le]
  calc
    _ ≤ 1+a/2*(N:ℝ)/(Real.log z)^2 + z^β*(1+Real.log (z^β)) :=
      add_le_add (add_le_add le_rfl hcompare) hsum
    _ = (z^β*(1+Real.log (z^β))+1) + a/2*(N:ℝ)/(Real.log z)^2 := by ring
    _ ≤ a/4*(2*(N:ℝ))/(Real.log z)^2 + a/2*N/(Real.log z)^2 := add_le_add herr le_rfl
    _ = _ := by ring

end AnalyticNumberTheory.SieveMethods
