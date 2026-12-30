import AnalyticNumberTheory.SieveMethods.EratosthenesPrimeCounting

/-! # The logarithmic cutoff in the sieve of Eratosthenes -/

noncomputable section
open Finset Real Filter Asymptotics
open AnalyticNumberTheory.PrimeDistribution
namespace AnalyticNumberTheory.SieveMethods

private theorem primePi_trivial {z : ℝ} (hz : 0 ≤ z) : primePi z ≤ z := by
  have hs : primeFinset z ⊆ Icc 1 ⌊z⌋₊ := by
    intro n hn
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hn
    exact mem_Icc.mpr ⟨hp.pos,hle⟩
  have h := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  rw [primePi_eq_card_primesLE]
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hz)

/-- At z = log u, even the crude bound π(z) ≤ z makes the divisor
error at most u^(log 2), independently of the translate. -/
theorem eratosthenes_primePi_log_cutoff {x u : ℝ} (hx : 0 ≤ x) (hu : 1 < log u) (hu₀ : 0 < u) :
    primePi (x+u) - primePi x ≤ u / log (log u) + u ^ log 2 + log u := by
  have hp := primePi_trivial (z := log u) (by linarith)
  refine (eratosthenes_primePi_interval hx hu₀.le hu).trans
    (add_le_add (add_le_add le_rfl ?_) hp)
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_def_of_pos hu₀,Real.exp_le_exp,mul_comm (log u)]
  exact mul_le_mul_of_nonneg_left hp (Real.log_nonneg (by norm_num))

private theorem log_cutoff_absorb {b : ℝ} (hb : b < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, u^b * log (log u) ≤ ε * u := by
  have h := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (sub_pos.mpr hb)).bound he
  filter_upwards [h,eventually_gt_atTop 1] with u hu hu₁
  have hu₀ : 0 < u := by linarith
  have hl := Real.log_pos hu₁
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos hl,
    abs_of_pos (Real.rpow_pos_of_pos hu₀ _)] at hu
  calc
    _ ≤ u^b * (ε * u^(1-b)) := by
      exact mul_le_mul_of_nonneg_left ((Real.log_le_self hl.le).trans hu) (by positivity)
    _ = ε * u := by rw [Real.rpow_sub hu₀,Real.rpow_one]; field_simp

/-- For every ε > 0 and all sufficiently large lengths u, the elementary
sieve bounds the number of primes in every (x,x+u] by (1+ε) u/log log u.
The threshold does not depend on x. -/
theorem eventually_eratosthenes_primePi_interval {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      primePi (x+u) - primePi x ≤ (1+ε) * u / log (log u) := by
  have hl : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1,h,log_cutoff_absorb hl (half_pos he),
    log_cutoff_absorb (by norm_num : (1/2:ℝ) < 1) (half_pos he)] with u h1 hu h2 h3 h4
  intro x hx
  have hu₀ : 0 < u := by linarith
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos (Real.log_pos hu),
    abs_of_pos (Real.rpow_pos_of_pos hu₀ _),one_mul] at h2
  have hd := Real.log_pos h1
  have h5 := (mul_le_mul_of_nonneg_right h2 hd.le).trans h4
  refine (eratosthenes_primePi_log_cutoff hx h1 hu₀).trans ?_
  rw [le_div_iff₀ hd,add_mul,add_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [h3,h5]

end AnalyticNumberTheory.SieveMethods
