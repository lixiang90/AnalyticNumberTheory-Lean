import AnalyticNumberTheory.AnalyticTools.Summation.AlternatingRemainder
import AnalyticNumberTheory.DirichletSeries.CahenTails
import AnalyticNumberTheory.DirichletSeries.AbscissaCriteria

/-! # Ordered convergence from decaying alternating coefficients -/

noncomputable section
open Complex Filter Finset
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) {w : ℕ → ℝ}

/-- Alternating real amplitudes are viewed as complex Dirichlet coefficients. -/
def alternatingWeight (w : ℕ → ℝ) (n : ℕ) : ℂ := ((-1:ℝ)^n * w n : ℝ)

/-- The amplitude is the modulus of each alternating coefficient. -/
theorem norm_alternatingWeight (hw : ∀ n, 0 ≤ w n) (n : ℕ) :
    ‖alternatingWeight w n‖ = w n := by
  rw [alternatingWeight, norm_real, norm_mul, norm_pow, Real.norm_of_nonneg (hw n)]
  simp

/-- Alternating coefficients decreasing in magnitude to zero give ordered
convergence at the origin and a first omitted term bound. -/
theorem alternatingWeight_remainder (hw : Antitone w) (ht : Tendsto w atTop (𝓝 0)) :
    F.ConvergesAt (alternatingWeight w) 0 ∧
      ∀ n, ‖F.sum (alternatingWeight w) 0 - F.partialSum (alternatingWeight w) 0 n‖ ≤ w n := by
  obtain ⟨L,hL,hB⟩ := exists_alternating_limit_with_error hw ht
  have he (n : ℕ) : F.partialSum (alternatingWeight w) 0 n =
      ((∑ k ∈ range n, (-1:ℝ)^k * w k : ℝ):ℂ) := by
    simp [partialSum,alternatingWeight]
  have hf : Tendsto (F.partialSum (alternatingWeight w) 0) atTop (𝓝 (L:ℂ)) := by
    rw [funext he]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hL
  have hc : F.ConvergesAt (alternatingWeight w) 0 := ⟨_,hf⟩
  refine ⟨hc,fun n => ?_⟩
  rw [tendsto_nhds_unique hc.tendsto hf, he, ← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact hB n

/-- An eventual exponential bound for a decreasing amplitude bounds the
ordered abscissa of the alternating series at the same exponent. -/
theorem abscissa_alternatingWeight_le (hw : Antitone w) (ht : Tendsto w atTop (𝓝 0))
    {C r : ℝ} (h : ∀ᶠ n in atTop, w n ≤ C * Real.exp (r*F n)) :
    F.abscissa (alternatingWeight w) ≤ (r:EReal) := by
  obtain ⟨hc,hb⟩ := F.alternatingWeight_remainder hw ht
  rw [F.abscissa_eq_exponentialRate_tail _ hc]
  exact F.exponentialRate_le_of_eventually_norm_le _ (C := C)
    (h.mono fun n hn => (hb n).trans hn)

/-- If the amplitudes decrease faster than every exponential in frequency,
the alternating series converges in the whole plane. -/
theorem abscissa_alternatingWeight_eq_bot (hw : Antitone w) (ht : Tendsto w atTop (𝓝 0))
    (h : ∀ r : ℝ, ∀ᶠ n in atTop, w n ≤ Real.exp (r*F n)) :
    F.abscissa (alternatingWeight w) = ⊥ := by
  apply (EReal.eq_bot_iff_forall_lt _).mpr
  intro y
  have he := F.abscissa_alternatingWeight_le hw ht (C := 1) (r := y-1) (by simpa using h (y-1))
  exact he.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
