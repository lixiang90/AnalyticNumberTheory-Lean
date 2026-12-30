import AnalyticNumberTheory.DirichletSeries.EulerProduct
import AnalyticNumberTheory.DirichletSeries.OrdinaryCalculus
import AnalyticNumberTheory.DirichletSeries.Uniqueness

/-! # The Euler logarithm as a Dirichlet series -/

noncomputable section
open Complex Filter Set Nat
open scoped Topology ArithmeticFunction.vonMangoldt
namespace AnalyticNumberTheory.DirichletSeries

/-- Pointwise multiplication by the von Mangoldt function. -/
def mangoldtTwist (f : ℕ → ℂ) (n : ℕ) : ℂ := f n * (Λ n : ℂ)

/-- The Euler logarithm, defined by the coefficients supported on prime powers.
For completely multiplicative f this is the logarithm normalized at infinity. -/
def eulerLog (f : ℕ → ℂ) : ℂ → ℂ := LSeries (divLog (mangoldtTwist f))

variable {f : ℕ → ℂ} {s : ℂ}

/-- At a positive power of p the logarithmic coefficient is the corresponding
coefficient of f divided by the exponent of p. -/
theorem divLog_mangoldtTwist_prime_pow (f : ℕ → ℂ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    divLog (mangoldtTwist f) (p^k) = f (p^k) / (k:ℂ) := by
  have hlog : (Real.log p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.log_ne_zero
  rw [divLog,mangoldtTwist,ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime hp,← Complex.natCast_log,Nat.cast_pow,
    Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp

/-- The logarithmic coefficients never exceed the original ones in modulus. -/
theorem norm_divLog_mangoldtTwist_le (f : ℕ → ℂ) (n : ℕ) :
    ‖divLog (mangoldtTwist f) n‖ ≤ ‖f n‖ := by
  rcases eq_or_ne n 0 with rfl|hn₀
  · simp [divLog]
  rcases eq_or_ne n 1 with rfl|hn₁
  · simp [divLog]
  have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [divLog,mangoldtTwist,← Complex.natCast_log,norm_div,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,mul_div_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hp).mpr
    ArithmeticFunction.vonMangoldt_le_log)

/-- Absolute convergence of the Euler logarithm at every point of absolute
convergence of f, including possible boundary points. -/
theorem summable_eulerLog (hs : LSeriesSummable f s) :
    LSeriesSummable (divLog (mangoldtTwist f)) s := by
  rw [LSeriesSummable,← summable_norm_iff] at hs ⊢
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
    LSeries.norm_term_le s (norm_divLog_mangoldtTwist_le f n)

/-- The absolute abscissa of the logarithmic coefficients is at most that of f. -/
theorem abscissaOfAbsConv_eulerLog_le (f : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (divLog (mangoldtTwist f)) ≤ LSeries.abscissaOfAbsConv f :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun _ h =>
    summable_eulerLog (LSeriesSummable_of_abscissaOfAbsConv_lt_re h)

/-- The same abscissa comparison applies to the von Mangoldt twist itself. -/
theorem abscissaOfAbsConv_mangoldtTwist_le (f : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (mangoldtTwist f) ≤ LSeries.abscissaOfAbsConv f := by
  simpa only [abscissaOfAbsConv_divLog] using abscissaOfAbsConv_eulerLog_le f

/-- Holomorphy throughout the open half-plane of absolute convergence of f. -/
theorem analyticOnNhd_eulerLog (f : ℕ → ℂ) :
    AnalyticOnNhd ℂ (eulerLog f) {s : ℂ | LSeries.abscissaOfAbsConv f < s.re} :=
  (LSeries_analyticOnNhd _).mono fun _ hs => lt_of_le_of_lt (abscissaOfAbsConv_eulerLog_le f) hs

/-- The sum of the principal logarithms of the individual Euler factors
agrees with the series grouped by prime powers. -/
theorem IsCompletelyMultiplicative.eulerLog_eq_prime_sum (hf : IsCompletelyMultiplicative f)
    (hs : LSeriesSummable f s) :
    eulerLog f s = ∑' p : Nat.Primes, -Complex.log (1 - f p * (p:ℂ)^(-s)) := by
  have he := eulerProduct_log_eq_LSeries_of_monoidWithZeroHom hf.toMonoidWithZeroHom hs
  simp only [Complex.natCast_log] at he
  exact he.symm

/-- Exponentiating the Euler logarithm gives the original L-series at each
point where it converges absolutely. -/
theorem IsCompletelyMultiplicative.exp_eulerLog (hf : IsCompletelyMultiplicative f)
    (hs : LSeriesSummable f s) : Complex.exp (eulerLog f s) = LSeries f s := by
  rw [hf.eulerLog_eq_prime_sum hs]
  exact eulerProduct_exp_log_of_monoidWithZeroHom hf.toMonoidWithZeroHom hs

/-- The normalization to zero holds uniformly in the imaginary part. -/
theorem exists_re_ge_norm_eulerLog_lt (hf : LSeries.abscissaOfAbsConv f < ⊤)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, ∀ s : ℂ, r ≤ s.re → ‖eulerLog f s‖ < ε := by
  obtain ⟨r,_,hr⟩ := exists_re_ge_norm_LSeries_sub_lt
    ((abscissaOfAbsConv_eulerLog_le f).trans_lt hf) hε
  refine ⟨r,fun s hs => ?_⟩
  simpa [eulerLog,divLog] using hr s hs

/-- In particular, the Euler logarithm tends to zero along the real axis. -/
theorem tendsto_eulerLog_atTop (hf : LSeries.abscissaOfAbsConv f < ⊤) :
    Tendsto (fun x : ℝ => eulerLog f x) atTop (𝓝 0) := by
  simpa [eulerLog,divLog] using LSeries.tendsto_atTop
    ((abscissaOfAbsConv_eulerLog_le f).trans_lt hf)

end AnalyticNumberTheory.DirichletSeries
