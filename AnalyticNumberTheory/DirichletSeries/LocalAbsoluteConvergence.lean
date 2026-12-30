import AnalyticNumberTheory.DirichletSeries.MoebiusInverse
import AnalyticNumberTheory.DirichletSeries.EulerProductConvergence

/-! # Recovering absolute convergence from the Möbius twist and local factors -/

noncomputable section
open Complex Filter Nat
open scoped ArithmeticFunction.Moebius Topology
namespace AnalyticNumberTheory.DirichletSeries

private theorem summable_geometric_tails {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : Summable u) : Summable (fun n => u n / |1-u n|) := by
  apply Summable.of_norm_bounded_eventually (hs.mul_left 2)
  filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn
  have ht : 0 < 1-u n := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (hu n) (abs_nonneg _)),abs_of_pos ht,div_le_iff₀ ht]
  nlinarith [hu n]

variable {f : ℕ → ℂ} {s : ℂ}

/-- At a prime the absolute values of the two local first terms agree. -/
theorem norm_term_moebiusTwist_prime (f : ℕ → ℂ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    ‖LSeries.term (moebiusTwist f) s p‖ = ‖LSeries.term f s p‖ := by
  simp [LSeries.norm_term_eq,moebiusTwist,ArithmeticFunction.moebius_apply_prime hp]

/-- Absolute convergence requires strict convergence of every local geometric series. -/
theorem IsCompletelyMultiplicative.norm_term_prime_lt_one (hf : IsCompletelyMultiplicative f)
    (h : LSeriesSummable f s) {p : ℕ} (hp : p.Prime) : ‖LSeries.term f s p‖ < 1 := by
  rw [LSeries.term_of_ne_zero hp.ne_zero,div_eq_mul_inv,← cpow_neg]
  exact norm_prime_term_lt_one_of_monoidWithZeroHom hf.toMonoidWithZeroHom h hp

/-- Absolute convergence of the Möbius twist supplies the summable majorant
at almost all primes. Strict local inequalities control the remaining primes. -/
theorem IsCompletelyMultiplicative.summable_of_moebiusTwist (hf : IsCompletelyMultiplicative f)
    (h : LSeriesSummable (moebiusTwist f) s)
    (hp : ∀ p : ℕ, p.Prime → ‖LSeries.term f s p‖ < 1) : LSeriesSummable f s := by
  let u (n : ℕ) := ‖LSeries.term (moebiusTwist f) s n‖
  have hu (n : ℕ) : 0 ≤ u n := norm_nonneg _
  have hs : Summable u := (show Summable _ from h).norm
  let g := lseriesTermHom f hf.2.1 (fun m n _ _ => hf.2.2 m n) s
  have hlocal (p : ℕ) (hpr : p.Prime) :
      Summable (fun j : ℕ => |‖g (p^j)‖|) ∧
      ∑' j : ℕ, |‖g (p^j)‖| ≤ 1 + u p / |1-u p| := by
    have hlt : ‖g p‖ < 1 := hp p hpr
    have he : u p = ‖g p‖ := norm_term_moebiusTwist_prime f s hpr
    simp only [abs_of_nonneg (norm_nonneg _)]
    simp only [map_pow,norm_pow,he]
    refine ⟨summable_geometric_of_lt_one (norm_nonneg _) hlt,?_⟩
    rw [tsum_geometric_of_lt_one (norm_nonneg _) hlt,abs_of_pos (sub_pos.mpr hlt)]
    have hpos := sub_pos.mpr hlt
    exact le_of_eq (by field_simp; ring)
  have ht := summable_of_local_euler_bounds (f := fun n => ‖g n‖)
    (by simp) (by simp) (fun _ => by rw [map_mul,norm_mul])
    (fun n => u n / |1-u n|) (fun n => div_nonneg (hu n) (abs_nonneg _))
    (summable_geometric_tails hu hs) hlocal
  simp only [abs_of_nonneg (norm_nonneg _)] at ht
  exact ht.of_norm

/-- Exact pointwise converse to absolute convergence of the Möbius twist. -/
theorem IsCompletelyMultiplicative.summable_iff_moebiusTwist_and_local
    (hf : IsCompletelyMultiplicative f) :
    LSeriesSummable f s ↔ LSeriesSummable (moebiusTwist f) s ∧
      ∀ p : ℕ, p.Prime → ‖LSeries.term f s p‖ < 1 :=
  ⟨fun h => ⟨LSeriesSummable_moebiusTwist h,fun _ => hf.norm_term_prime_lt_one h⟩,
    fun h => hf.summable_of_moebiusTwist h.1 h.2⟩

end AnalyticNumberTheory.DirichletSeries
