import AnalyticNumberTheory.DirichletSeries.PerronWeightedKernel

/-! # The three finite-height errors in shifted Perron inversion -/

noncomputable section
open Complex Finset
namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ : ℂ} {x b T A : ℝ}

/-- Off-jump kernel error for a single index of the central band. -/
def perronBandError (a : ℕ → ℂ) (s₀ : ℂ) (x b T : ℝ) (n : ℕ) : ℝ :=
  if x/2 ≤ n ∧ (n:ℝ) ≠ x then
    ‖LSeries.term a s₀ n‖ * ‖perronKernel (x/n) b T - (perronLimit (x/n) : ℂ)‖
  else 0

/-- The central error at each index is bounded by its own coefficient
multiplied by the capped distance weight. -/
theorem perronBandError_le (a : ℕ → ℂ) (s₀ : ℂ) (hx : 0 < x) (hb : 0 < b) (hT : 0 < T)
    {n : ℕ} (hn : n ∈ Icc 1 ⌊2*x⌋₊) :
    perronBandError a s₀ x b T n ≤
      3 * (2:ℝ)^|s₀.re+b| * x^(-s₀.re) * (‖a n‖ * perronDistanceWeight x T n) := by
  unfold perronBandError
  split_ifs with h
  · exact perron_central_error_le a s₀ hx (mem_Icc.mp hn).1 h.1
      ((Nat.le_floor_iff (by positivity : 0 ≤ 2*x)).mp (mem_Icc.mp hn).2) h.2 hb hT
  · have := perronDistanceWeight_nonneg hx hT n
    positivity

/-- For 1 ≤ x < 2 the absolute mass on the line absorbs the central
errors except for the nearest index, uniformly as x approaches one. -/
theorem sum_perronBandError_small (hx : 1 ≤ x) (h₂ : x < 2) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) :
    ∑ n ∈ (Icc 1 ⌊2*x⌋₊).erase (perronNearest x), perronBandError a s₀ x b T n ≤
      (12*x^b/T) * ∑' n, ‖LSeries.term a (s₀+b) n‖ := by
  have hx₀ : 0 < x := by linarith
  let S := (Icc 1 ⌊2*x⌋₊).erase (perronNearest x)
  calc
    _ ≤ ∑ n ∈ S, (12*x^b/T) * ‖LSeries.term a (s₀+b) n‖ := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hne,hN⟩ := mem_erase.mp hn
      obtain ⟨hpos,hhi⟩ := mem_Icc.mp hN
      unfold perronBandError
      split_ifs with h
      · have hk := norm_perronKernel_sub_limit_le_weight hx₀ hpos h.1
          ((Nat.le_floor_iff (by positivity : 0 ≤ 2*x)).mp hhi) h.2 hb hT
        have hw := perronDistanceWeight_le_of_lt_two hx h₂ hT hne
        have hu := hk.trans (mul_le_mul_of_nonneg_left hw (by positivity))
        refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq ?_
        rw [show 12*x^b/T = 12/T*x^b by ring,mul_assoc (12/T),
          ← norm_term_mul_perron_rpow a s₀ b hx₀ hpos]
        ring
      · positivity
    _ = (12*x^b/T) * ∑ n ∈ S, ‖LSeries.term a (s₀+b) n‖ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (ha.norm.sum_le_tsum S (fun _ _ => norm_nonneg _))
      (by positivity)

/-- For x ≥ 2 all other central indices cost at most a multiple of
x min(1, log x/T) times a bound for the corresponding coefficients. -/
theorem sum_perronBandError_large (s₀ : ℂ) (hx : 2 ≤ x) (hb : 0 < b) (hT : 0 < T) (hA : 0 ≤ A)
    (hbound : ∀ n ∈ Icc 1 ⌊2*x⌋₊, n ≠ perronNearest x → ‖a n‖ ≤ A) :
    ∑ n ∈ (Icc 1 ⌊2*x⌋₊).erase (perronNearest x), perronBandError a s₀ x b T n ≤
      3 * (2:ℝ)^|s₀.re+b| * x^(-s₀.re) * (A * (20*x*min 1 (Real.log x/T))) := by
  have hx₀ : 0 < x := by linarith
  let S := (Icc 1 ⌊2*x⌋₊).erase (perronNearest x)
  let K := 3 * (2:ℝ)^|s₀.re+b| * x^(-s₀.re)
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∑ n ∈ S, K * (A * perronDistanceWeight x T n) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hne,hmem⟩ := mem_erase.mp hn
      exact (perronBandError_le a s₀ hx₀ hb hT hmem).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound n hmem hne)
          (perronDistanceWeight_nonneg hx₀ hT n)) hK)
    _ = K * (A * ∑ n ∈ S, perronDistanceWeight x T n) := by rw [mul_sum]; simp_rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_perronDistanceWeight_erase_le hx hT) hA) hK

/-- The exact jump at x = n is charged to the absolute sum on the line,
so the distance-dependent term can be zero there. -/
theorem perron_jump_le_mass (hx : 0 < x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) :
    (∑ n ∈ Icc 1 ⌊2*x⌋₊, if (n:ℝ) = x then ‖LSeries.term a s₀ n‖ * (b/(Real.pi*T)) else 0) ≤
      (b*x^b/T) * ∑' n, ‖LSeries.term a (s₀+b) n‖ := by
  let S := Icc 1 ⌊2*x⌋₊
  calc
    _ ≤ ∑ n ∈ S, (b*x^b/T) * ‖LSeries.term a (s₀+b) n‖ := by
      refine sum_le_sum fun n hn => ?_
      split_ifs with he
      · have h := norm_term_mul_perron_rpow a s₀ b hx (mem_Icc.mp hn).1
        rw [← he,div_self (he.trans_ne hx.ne'),Real.one_rpow,mul_one,he] at h
        rw [h]
        have ht : b/(Real.pi*T) ≤ b/T := div_le_div_of_nonneg_left hb.le hT
          (by nlinarith [Real.pi_gt_three])
        exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
      · positivity
    _ = (b*x^b/T) * ∑ n ∈ S, ‖LSeries.term a (s₀+b) n‖ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (ha.norm.sum_le_tsum S (fun _ _ => norm_nonneg _))
      (by positivity)

end AnalyticNumberTheory.DirichletSeries
