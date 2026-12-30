import AnalyticNumberTheory.SieveMethods.PureBrunRange

/-! # An asymptotic formula in families of pure sieves -/

noncomputable section
open Filter Real
open scoped Topology
namespace AnalyticNumberTheory.SieveMethods

private theorem normalized_pure_error {S X V Q R E W b : ℝ} (hX : 0 < X) (hV : 0 < V)
    (hcount : |S-X*V| ≤ |X| * V * Q+R) (hr : R ≤ X^b) (hv : V⁻¹ ≤ E*W) :
    ‖S/(X*V)-1‖ ≤ Q + E*(W/X^(1-b)) := by
  have hp := mul_pos hX hV
  rw [Real.norm_eq_abs,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  rw [abs_of_pos hX] at hcount
  calc
    _ ≤ (X*V*Q+X^b)/(X*V) := div_le_div_of_nonneg_right
      (hcount.trans (add_le_add le_rfl hr)) hp.le
    _ = Q + X^b/X * V⁻¹ := by field_simp
    _ ≤ Q + X^b/X * (E*W) := by gcongr
    _ = _ := by rw [Real.rpow_sub hX,Real.rpow_one]; field_simp

/-- The pure Brun asymptotic for families of finite sieves. Both the
sequence and the sifting primes may vary. If X and z tend to infinity,
Q = u exp(1+u) < 1 and log z ≤ a log X/log log X with aAB/u < 1, then
the sifted count divided by X times the local Euler product tends to one. -/
theorem tendsto_pure_brun_ratio {ι : Type*} {l : Filter ι} {s : ι → SieveData} {z : ι → ℝ}
    {A B u a : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) (ha : 0 < a)
    (hQ : u*Real.exp (1+u) < 1) (hb : a*(A*B/u) < 1)
    (hX : Tendsto (fun i => (s i).X) l atTop) (hz : Tendsto z l atTop)
    (hs : ∀ᶠ i in l, (s i).pureBrunBounds (z i) A B)
    (hcut : ∀ᶠ i in l, Real.log (z i) ≤ a*Real.log (s i).X/Real.log (Real.log (s i).X)) :
    Tendsto (fun i => (siftedCount (s i).A (s i).prodPrimes (z i):ℝ) /
      ((s i).X*(s i).eulerProd (z i))) l (𝓝 1) := by
  let Q := u*Real.exp (1+u)
  have hT : Tendsto (fun i => pureBrunOrder A B u (z i)) l atTop := by
    have ht := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hz)
    exact ((tendsto_atTop_add_const_left l 1 ht).const_mul_atTop (mul_pos hA hB)).atTop_div_const hu
  have h₁ := (tendsto_rpow_atTop_of_base_lt_one Q
    (by have : 0 < Q := by dsimp [Q]; positivity
        linarith) hQ).comp hT
  have h₂ := (((isLittleO_log_rpow_rpow_atTop (A*B) (sub_pos.mpr hb)).tendsto_div_nhds_zero).comp
    hX).const_mul (Real.exp (A*B))
  have hlim := h₁.add h₂
  simp only [mul_zero,add_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [hz.eventually (eventually_pure_brun_estimate hA hB hu hQ),
    hz.eventually (eventually_pure_brun_inv_product_le hA hB),
    hX.eventually (eventually_pure_brun_level_le hA hB hu ha),
    hX.eventually_gt_atTop 0,hz.eventually_gt_atTop 1,hs,hcut]
    with i hest hv hlevel hx hzi hsi hci
  obtain ⟨hzx,hR⟩ := hlevel (z i) hzi hci
  have hV := (hv (s i) hsi).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.log_pos hzi).le (Real.log_le_log (zero_lt_one.trans hzi) hzx)
      (mul_pos hA hB).le) (Real.exp_pos _).le)
  exact normalized_pure_error hx ((s i).eulerProd_pos _) (hest (s i) hsi) hR hV

end AnalyticNumberTheory.SieveMethods
