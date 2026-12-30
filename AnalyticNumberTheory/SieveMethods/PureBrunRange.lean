import AnalyticNumberTheory.SieveMethods.PureBrunEstimate

/-! # The logarithmic range of the pure Brun sieve -/

noncomputable section
open Filter Real
open scoped Topology
namespace AnalyticNumberTheory.SieveMethods

/-- If log z ≤ a log X/log log X, the arithmetic term in the pure
sieve is at most X^(aAB/u). The small gain in log log z absorbs the
rounding of the truncation order, even at the endpoint. -/
theorem eventually_pure_brun_level_le {A B u a : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu : 0 < u) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ z : ℝ, 1 < z → Real.log z ≤ a*Real.log X/Real.log (Real.log X) →
      z ≤ X ∧ z^(1+pureBrunOrder A B u z) ≤ X^(a*(A*B/u)) := by
  let K := A*B/u
  have hK : 0 < K := by dsimp [K]; positivity
  let D := 1+K⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (a*Real.exp D)]
    with X hX h
  intro z hz hcut
  have hX₀ := zero_lt_one.trans hX
  have hz₀ := zero_lt_one.trans hz
  have hlX := Real.log_pos hX
  have hlz := Real.log_pos hz
  have hLL : 0 < Real.log (Real.log X) := (by positivity : 0 < a*Real.exp D).trans_le h
  have hcut' := (le_div_iff₀ hLL).mp hcut
  have hscale : Real.log z*Real.exp D ≤ Real.log X := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = Real.log z*(a*Real.exp D) := by ring
      _ ≤ Real.log z*Real.log (Real.log X) := mul_le_mul_of_nonneg_left h hlz.le
      _ ≤ _ := hcut'
  have hzx : z ≤ X := (Real.log_le_log_iff hz₀ hX₀).mp
    ((le_mul_of_one_le_right hlz.le (Real.one_le_exp hD.le)).trans hscale)
  have hlog := Real.log_le_log (mul_pos hlz (Real.exp_pos _)) hscale
  rw [Real.log_mul hlz.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hT : 1+pureBrunOrder A B u z ≤ K*Real.log (Real.log X) := by
    calc
      _ = K*(Real.log (Real.log z)+D) := by
        rw [show pureBrunOrder A B u z = K*(1+Real.log (Real.log z)) by
          dsimp [pureBrunOrder,K]; ring]
        dsimp [D]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hK.le
  refine ⟨hzx,?_⟩
  rw [Real.rpow_def_of_pos hz₀,Real.rpow_def_of_pos hX₀,Real.exp_le_exp]
  calc
    _ ≤ Real.log z*(K*Real.log (Real.log X)) := mul_le_mul_of_nonneg_left hT hlz.le
    _ = K*(Real.log z*Real.log (Real.log X)) := by ring
    _ ≤ K*(a*Real.log X) := mul_le_mul_of_nonneg_left hcut' hK.le
    _ = _ := by dsimp [K]; ring

/-- The reciprocal Euler product grows at most as exp(AB)(log z)^(AB)
under the local bounds of the pure sieve. -/
theorem eventually_pure_brun_inv_product_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ z : ℝ in atTop, ∀ s : SieveData, s.pureBrunBounds z A B →
      (s.eulerProd z)⁻¹ ≤ Real.exp (A*B)*(Real.log z)^(A*B) := by
  filter_upwards [eventually_log_inv_eulerProd_le hA hB,eventually_gt_atTop (1:ℝ)]
    with z h hz
  intro s hs
  obtain ⟨hpz,hω,hb,_⟩ := hs
  have he := Real.exp_le_exp.mpr (h s hpz hω hb)
  rw [Real.exp_log (inv_pos.mpr (s.eulerProd_pos z)),mul_add,mul_one,Real.exp_add] at he
  rw [Real.rpow_def_of_pos (Real.log_pos hz),mul_comm (Real.log (Real.log z))]
  exact he

end AnalyticNumberTheory.SieveMethods
