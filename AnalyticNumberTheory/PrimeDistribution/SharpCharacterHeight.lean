import AnalyticNumberTheory.PrimeDistribution.CharacterPerronRectangle
import AnalyticNumberTheory.DirichletLFunctions.RectangularCount

/-! # Arbitrary real heights in the sharp primitive zero sum -/

noncomputable section

open Complex Filter Finset
open scoped Topology Classical
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- A unit change in the truncation adds at most O(x log(q(T+2))/T), uniformly in
the nonprincipal character, even for heights much larger than the physical endpoint. -/
theorem norm_sharpCharacterZeroSum_sub_height {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) {x T U : ℝ} (hx : 1 ≤ x) (hT : 0 < T) (htu : T ≤ U) (hut : U ≤ T+1) :
    ‖sharpCharacterZeroSum χ x U-sharpCharacterZeroSum χ x T‖ ≤
      (x/T)*(3*jensenUnitZeroDensityConst*Real.log ((q : ℝ)*(T+2))) := by
  let S := criticalStripZeroFinset χ (-T) T
  let V := criticalStripZeroFinset χ (-U) U
  let m (z : ℂ) : ℕ := analyticOrderNatAt χ.LFunction z
  have hsub : S ⊆ V := by
    intro z hz
    obtain ⟨hl,hr,hb,ht,hL⟩ := (mem_criticalStripZeroFinset χ).mp hz
    exact (mem_criticalStripZeroFinset χ).mpr ⟨hl,hr,by linarith,ht.trans htu,hL⟩
  have he := sum_sdiff hsub (f:=fun z => (m z : ℝ))
  have hS : ∑ z ∈ S,(m z : ℝ) = (zeroCountL χ T : ℝ) := by simp [S,m,zeroCountL]
  have hV : ∑ z ∈ V,(m z : ℝ) = (zeroCountL χ U : ℝ) := by simp [V,m,zeroCountL]
  rw [hS,hV] at he
  have hcount := zeroCountL_add_one_sub_le hn hT.le
  rw [abs_of_nonneg hT.le] at hcount
  have hmono : (zeroCountL χ U : ℝ) ≤ zeroCountL χ (T+1) := by exact_mod_cast zeroCountL_mono χ hut
  have hm : ∑ z ∈ V\S,(m z : ℝ) ≤ 3*jensenUnitZeroDensityConst*Real.log ((q : ℝ)*(T+2)) := by linarith
  unfold sharpCharacterZeroSum
  rw [←sum_sdiff_eq_sub hsub]
  apply (norm_sum_le ..).trans
  calc ∑ z ∈ V\S,‖(m z : ℂ)*((x : ℂ)^z/z)‖ ≤ ∑ z ∈ V\S,(x/T)*(m z : ℝ) := by
         apply sum_le_sum
         intro z hz
         obtain ⟨hv,hs⟩ := mem_sdiff.mp hz
         obtain ⟨hl,hr,_,_,hL⟩ := (mem_criticalStripZeroFinset χ).mp hv
         have hi : T ≤ |z.im| := le_of_not_gt fun h => hs ((mem_criticalStripZeroFinset χ).mpr
           ⟨hl,hr,(abs_lt.mp h).1.le,(abs_lt.mp h).2.le,hL⟩)
         rw [norm_mul,Complex.norm_natCast,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx),
           mul_comm (x/T)]
         apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
         exact div_le_div₀ (by linarith) (by simpa using Real.rpow_le_rpow_of_exponent_le hx hr.le)
           hT (hi.trans (Complex.abs_im_le_norm _))
       _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- A limit obtained at one chosen height in each unit interval is the symmetric limit
over all real heights; the two signs of the ordinate vary together. -/
theorem tendsto_sharpCharacterZeroSum_of_unit_heights {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) {t : ℕ → ℝ}
    (ht : ∀ n : ℕ, (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1) {v : ℂ}
    (hv : Tendsto (fun n => sharpCharacterZeroSum χ x (t n)) atTop (𝓝 v)) :
    Tendsto (sharpCharacterZeroSum χ x) atTop (𝓝 v) := by
  let K := 9*jensenUnitZeroDensityConst*x
  have hJ := jensenUnitZeroDensityConst_pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hstep {n : ℕ} (hn₂ : 2 ≤ n) (hqn : q ≤ n) {u : ℝ} (hu : (n : ℝ) ≤ u ∧ u ≤ (n : ℝ)+1) :
      ‖sharpCharacterZeroSum χ x u-sharpCharacterZeroSum χ x n‖ ≤ K*(Real.log n/n) := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    have hqR : (q : ℝ) ≤ n := by exact_mod_cast hqn
    have h3 : (q : ℝ)*(n+2) ≤ (n : ℝ)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hqR (show 0 ≤ (n:ℝ)+2 by positivity),
        mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) (show 0 ≤ (n:ℝ)^2+(n:ℝ) by positivity)]
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hlog := Real.log_le_log (show 0 < (q : ℝ)*(n+2) by positivity) h3
    rw [Real.log_pow] at hlog
    apply (norm_sharpCharacterZeroSum_sub_height hn hx (by linarith) hu.1 hu.2).trans
    dsimp only [K]
    calc _ ≤ (x/n)*(3*jensenUnitZeroDensityConst*(3*Real.log n)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hlog) (by positivity)) (by positivity)
         _ = _ := by ring
  have Hfloor : Tendsto (fun a : ℝ => ⌊a⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hrate : Tendsto (fun u : ℝ => Real.log u/u) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hz : Tendsto (fun a : ℝ => sharpCharacterZeroSum χ x a-sharpCharacterZeroSum χ x (t ⌊a⌋₊))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa using (hrate.const_mul (2*K)).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp Hfloor))
    filter_upwards [Hfloor.eventually (eventually_ge_atTop (max 2 q)),eventually_ge_atTop (0:ℝ)] with a ha ha₀
    have hA := (le_max_left 2 q).trans ha
    have hQ := (le_max_right 2 q).trans ha
    have h₁ := hstep hA hQ ⟨Nat.floor_le ha₀,(Nat.lt_floor_add_one a).le⟩
    have h₂ := hstep hA hQ (ht ⌊a⌋₊)
    have hh := norm_sub_le (sharpCharacterZeroSum χ x a-sharpCharacterZeroSum χ x ⌊a⌋₊)
      (sharpCharacterZeroSum χ x (t ⌊a⌋₊)-sharpCharacterZeroSum χ x ⌊a⌋₊)
    rw [sub_sub_sub_cancel_right] at hh
    dsimp only [Function.comp_apply]
    linarith
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hz.add (hv.comp Hfloor)

end AnalyticNumberTheory.PrimeDistribution
