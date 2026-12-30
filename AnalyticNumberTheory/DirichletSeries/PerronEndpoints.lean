import AnalyticNumberTheory.DirichletSeries.NearestPerron

/-! # Integer, nonintegral and half-integer cutoffs for shifted Perron inversion -/

noncomputable section
open Complex Finset
namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ : ℂ} {x b T A B : ℝ} {N : ℕ}

/-- The nonintegral version retains the ordinary sum and the capped
distance error, evaluated at the actual distance from the closest integer. -/
theorem shiftedPerron_nonintegral_le (hx : 1 ≤ x) (hne : ∀ n : ℕ, (n:ℝ) ≠ x)
    (hb : 0 < b) (hT : 0 < T) (ha : LSeriesSummable a (s₀+b))
    (hB : (∑' n, ‖LSeries.term a (s₀+b) n‖) ≤ B)
    {H : ℝ → ℝ} (hH : MonotoneOn H (Set.Ici 1)) (hcoeff : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ H n) :
    ‖shiftedPerronIntegral a s₀ x b T - dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤
      (13+b)*x^b/T*B + 3*(2:ℝ)^|s₀.re+b| * x^(-s₀.re) *
        (H (2*x) * (20*x*min 1 (Real.log x/T)) +
          H (perronNearest x) * min 1 (x/(T*|x-(perronNearest x:ℝ)|))) := by
  simpa only [midpointPartialSum,hne,ite_false,dirichletPartialSum,shiftedPerronErrorBound,
    perronDistanceWeight] using shiftedPerron_majorant_le hx hb hT ha hB hH hcoeff

/-- At an integer the half-weighted endpoint needs no separate
distance term. This includes the cutoff N = 1. -/
theorem shiftedPerron_nat_le (hN : 1 ≤ N) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) (hB : (∑' n, ‖LSeries.term a (s₀+b) n‖) ≤ B)
    {H : ℝ → ℝ} (hH : MonotoneOn H (Set.Ici 1)) (hcoeff : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ H n) :
    ‖shiftedPerronIntegral a s₀ N b T -
      (dirichletPartialSum a s₀ (N-1) + (1/2 : ℂ) * LSeries.term a s₀ N)‖ ≤
      (13+b)*(N:ℝ)^b/T*B + 3*(2:ℝ)^|s₀.re+b| * (N:ℝ)^(-s₀.re) *
        (H (2*N) * (20*N*min 1 (Real.log N/T))) := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  simpa only [midpointPartialSum_nat _ hN,dirichletPartialSum,shiftedPerronErrorBound,
    perronNearest_nat,perronDistanceWeight_self,mul_zero,add_zero] using
    shiftedPerron_majorant_le hx hb hT ha hB hH hcoeff

/-- At a half-integer the closest term is absorbed in the ordinary
near-band estimate. -/
theorem perronDistanceWeight_half_le (hN : 1 ≤ N) (hT : 0 < T) :
    let y := (N:ℝ)+1/2
    perronDistanceWeight y T N ≤ 6*y*min 1 (Real.log y/T) := by
  intro y
  have hy : 3/2 ≤ y := by
    unfold y
    linarith [show (1:ℝ) ≤ N by exact_mod_cast hN]
  have hy₀ : 0 < y := by linarith
  have hi : y⁻¹ ≤ 2/3 := by rw [inv_le_iff_one_le_mul₀ hy₀]; linarith
  have hl : 1/3 ≤ Real.log y := by linarith [Real.one_sub_inv_le_log_of_pos hy₀]
  have hd : |y-N| = 1/2 := by rw [show y-N=1/2 by unfold y; ring,abs_of_pos (by norm_num)]
  rw [perronDistanceWeight,hd,mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans ?_)
  calc
    _ = 6*y*((1/3)/T) := by ring
    _ ≤ _ := by gcongr

/-- Half-integer truncation with a complex shift, any b > 0 and T > 0.
Only an upper bound on the coefficients through 2N+1 is required. -/
theorem shiftedPerron_half_le (hN : 1 ≤ N) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) (hB : (∑' n, ‖LSeries.term a (s₀+b) n‖) ≤ B)
    (hA : 0 ≤ A) (hcoeff : ∀ n ∈ Icc 1 (2*N+1), ‖a n‖ ≤ A) :
    let y := (N:ℝ)+1/2
    ‖shiftedPerronIntegral a s₀ y b T - dirichletPartialSum a s₀ N‖ ≤
      (13+b)*y^b/T*B + 3*(2:ℝ)^|s₀.re+b| * y^(-s₀.re) *
        (A * (26*y*min 1 (Real.log y/T))) := by
  intro y
  have hy : 1 ≤ y := by unfold y; linarith [show (1:ℝ) ≤ N by exact_mod_cast hN]
  have hy₀ : 0 < y := by linarith
  have hn (n : ℕ) : (n:ℝ) ≠ y := by
    intro e
    have he := congrArg perronNearest e
    rw [perronNearest_nat,show perronNearest y = N from perronNearest_half N] at he
    rw [he] at e
    unfold y at e
    linarith
  have hf : ⌊y⌋₊ = N := by
    apply Nat.floor_eq_iff hy₀.le |>.mpr
    unfold y
    constructor <;> linarith
  have hf₂ : ⌊2*y⌋₊ = 2*N+1 := by
    rw [show 2*y = ((2*N+1:ℕ):ℝ) by unfold y; push_cast; ring,Nat.floor_natCast]
  have h := shiftedPerron_nearest_le hy hb hT ha hA
    (fun n h _ => hcoeff n (by rwa [hf₂] at h))
  have hc := hcoeff N (mem_Icc.mpr ⟨hN,by omega⟩)
  have hu : ‖a (perronNearest y)‖ ≤ A := by rwa [show perronNearest y = N from perronNearest_half N]
  have h' := h.trans (shiftedPerronErrorBound_mono s₀ hy hb hT hB le_rfl hu)
  simp only [midpointPartialSum,hn,ite_false,hf,shiftedPerronErrorBound,
    show perronNearest y = N from perronNearest_half N] at h'
  apply h'.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hw : perronDistanceWeight y T N ≤ 6*y*min 1 (Real.log y/T) :=
    perronDistanceWeight_half_le hN hT
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hA)).trans_eq (by ring)

end AnalyticNumberTheory.DirichletSeries
