import AnalyticNumberTheory.DirichletLFunctions.VinogradovStrips
import AnalyticNumberTheory.PrimeDistribution.VinogradovKorobovWidth

/-! # Uniform Dirichlet growth on Vinogradov–Korobov disks -/

noncomputable section

open Complex Real Filter
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

/-- At strip width r the entire period dependence is qʳ. The additive
1+1/r estimates the initial period directly by an integral. -/
theorem LFunction_growth_at_strip_width :
    ∃ K : ℝ, 0<K ∧ ∃ B : ℝ, 0<B ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {s : ℂ} {r : ℝ}, 0<r → r≤1/4 → 1-r≤s.re → 2≤|s.im| →
      ‖χ.LFunction s‖ ≤ (q:ℝ)^r*(1+1/r+B*(Real.log |s.im|)^(2/3:ℝ)*
        Real.exp (K*r^(3/2:ℝ)*Real.log |s.im|)) := by
  obtain ⟨K,hK,B,hB,H⟩ := LFunction_vinogradov_bound
  refine ⟨K,hK,B,hB,?_⟩
  intro q _ χ s r hr hr' hσ ht
  have hs : 0<s.re := by linarith
  have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hlog : 0≤Real.log |s.im| := Real.log_nonneg (by linarith)
  have htail := Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hσ] : 1-s.re≤r)
  have hmax : max (1-s.re) 0 ≤ r := max_le (by linarith) hr.le
  have hpow := Real.rpow_le_rpow (le_max_right _ _) hmax (by norm_num : (0:ℝ)≤3/2)
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) hlog)
  have hpre := first_period_power_sum_le (NeZero.pos q) hr hs.le hσ
  apply (H χ hs ht).trans
  rw [mul_add]
  exact add_le_add hpre (mul_le_mul htail (mul_le_mul_of_nonneg_left hex
    (mul_nonneg hB.le (Real.rpow_nonneg hlog _))) (by positivity) (by positivity))

/-- On either of the first two harmonic disks, the logarithm of the
period-independent part is at most a constant times log log T. -/
theorem LFunction_vinogradov_disk_growth :
    ∃ A : ℝ, 1≤A ∧ ∀ᶠ T : ℝ in atTop,
      let L := Real.log T
      let l := Real.log L
      let r := (l/L)^(2/3:ℝ)
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
        1-r≤z.re → 3*T/4≤|z.im| → |z.im|≤3*(3*T/4) →
          ‖χ.LFunction z‖ ≤ Real.exp (r*Real.log (q:ℝ)+A*l) := by
  obtain ⟨K,hK,B,hB,H⟩ := LFunction_growth_at_strip_width
  let A := 4+2*K
  refine ⟨A,by dsimp [A]; linarith,?_⟩
  have hsmall := Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ)<1)).bound (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/4) (3/2:ℝ)))
  filter_upwards [eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (max 4 B),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,hsmall] with T hT hL₀ hl₀ hs
  intro L l r q _ χ z hz ht ht'
  change max 4 B≤L at hL₀
  change 1≤l at hl₀
  have hL₄ := (le_max_left ..).trans hL₀
  have hLB := (le_max_right ..).trans hL₀
  have hL : 0<L := by linarith
  have hl : 0<l := by linarith
  have hr : 0<r := Real.rpow_pos_of_pos (div_pos hl hL) _
  change ‖l‖≤(1/4:ℝ)^(3/2:ℝ)*‖L^(1:ℝ)‖ at hs
  rw [Real.rpow_one,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg hL.le] at hs
  have hr' : r≤1/4 := by
    apply (Real.rpow_le_rpow (div_nonneg hl.le hL.le) ((div_le_iff₀ hL).mpr hs) (by norm_num : (0:ℝ)≤2/3)).trans_eq
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/4),show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]
  have hRpow : r^(3/2:ℝ)*L=l := by
    dsimp only [r]
    rw [←Real.rpow_mul (div_nonneg hl.le hL.le),show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one,div_mul_cancel₀ _ hL.ne']
  have hrec : 1/r≤L := by
    have hfrac : l/L≤1 := (div_le_one hL).mpr ((Real.log_le_sub_one_of_pos hL).trans (by linarith))
    have hle : l/L≤r := by
      dsimp only [r]
      simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hl hL) hfrac (by norm_num : (2/3:ℝ)≤1)
    apply (div_le_iff₀ hr).mpr
    have H' := (div_le_iff₀ hL).mp hle
    linarith only [hl₀,H',mul_comm r L]
  have ht₁ : 2≤|z.im| := by linarith
  have hlog : 1≤Real.log |z.im| := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hzlog : Real.log |z.im|≤2*L := by
    have hts : |z.im|≤T^2 := by nlinarith only [ht',hT,sq_nonneg (T-3)]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < |z.im|) hts
  have htlog : (Real.log |z.im|)^(2/3:ℝ) ≤ 2*L := by
    apply le_trans _ hzlog
    simpa using Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (2/3:ℝ)≤1)
  have hpow : K*r^(3/2:ℝ)*Real.log |z.im|≤2*K*l := by
    nlinarith only [mul_le_mul_of_nonneg_left hzlog (mul_nonneg hK.le (Real.rpow_nonneg hr.le (3/2:ℝ))),congrArg (fun a:ℝ=>K*a) hRpow]
  have hExp : 1≤Real.exp (2*K*l) := Real.one_le_exp (by positivity)
  have hpref : 1+1/r+B*(Real.log |z.im|)^(2/3:ℝ) ≤ L^4 := by
    have HH := mul_le_mul hLB htlog (Real.rpow_nonneg (by linarith : 0≤Real.log |z.im|) _) hL.le
    nlinarith only [hrec,HH,hL₄,sq_nonneg (L^2-2),sq_nonneg (L-2),mul_nonneg (sq_nonneg L) (by linarith : 0≤L-4)]
  apply (H χ hr hr' hz ht₁).trans
  rw [Real.exp_add,show r*Real.log (q:ℝ) = Real.log (q:ℝ)*r by ring,← Real.rpow_def_of_pos (Nat.cast_pos.mpr (NeZero.pos q))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have ha : 0≤1+1/r := by positivity
  calc
    _ ≤ (1+1/r+B*(Real.log |z.im|)^(2/3:ℝ))*Real.exp (2*K*l) := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right ha hExp)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (by positivity))
    _ ≤ L^4*Real.exp (2*K*l) := mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = _ := by
      rw [show A*l=(4:ℕ)*l+2*K*l by dsimp only [A]; push_cast; ring,Real.exp_add,Real.exp_nat_mul,Real.exp_log hL]

end AnalyticNumberTheory.DirichletLFunctions
