import AnalyticNumberTheory.DirichletSeries.FrequencyConvergence

/-! # Uniform convergence in exponentially widening regions -/

noncomputable section
open Complex Filter Set
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

/-- A region centered at a base point in which the permitted imaginary
displacement grows exponentially with the real displacement. -/
def exponentialRegion (s₀ : ℂ) (K H : ℝ) : Set ℂ :=
  {s | |s.im-s₀.im| ≤ K * |s.re-s₀.re| * Real.exp (H*(s.re-s₀.re))}

variable {s₀ s : ℂ} {K H α δ : ℝ}

/-- Convert the coordinate conditions to a bound in terms of the distance
from the growth line, allowing a line to the left of the base point. -/
theorem norm_sub_le_of_mem_exponentialRegion
    (hδ : 0 < δ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hs : s ∈ exponentialRegion s₀ K H) (hr : s₀.re + α + δ ≤ s.re) :
    let d := (s-s₀).re-α
    ‖s-s₀‖ ≤ ((1+|α|/δ) * (1+K*Real.exp (H*α))) * d * Real.exp (H*d) := by
  let x := (s-s₀).re
  let d := x-α
  have hd : δ ≤ d := by unfold d x; rw [sub_re]; linarith
  have hd' := hδ.trans_le hd
  have hx : |x| ≤ (1+|α|/δ) * d := by
    calc
      |x| = |d+α| := by rw [show d+α=x by unfold d; ring]
      _ ≤ |d|+|α| := abs_add_le _ _
      _ = d + (|α|/δ)*δ := by rw [abs_of_pos hd',div_mul_cancel₀ _ hδ.ne']
      _ ≤ d + (|α|/δ)*d := by gcongr
      _ = _ := by ring
  have he : Real.exp (H*x) = Real.exp (H*α) * Real.exp (H*d) := by
    rw [← Real.exp_add,show H*x=H*α+H*d by unfold d; ring]
  have hi : |(s-s₀).im| ≤ K * |x| * Real.exp (H*x) := by
    simpa only [exponentialRegion,mem_ofPred_eq,x,sub_re,sub_im] using hs
  rw [he] at hi
  have he' : 1 ≤ Real.exp (H*d) := Real.one_le_exp (mul_nonneg hH hd'.le)
  calc
    ‖s-s₀‖ ≤ |x| + |(s-s₀).im| := norm_le_abs_re_add_abs_im _
    _ ≤ |x| * Real.exp (H*d) + K * |x| * (Real.exp (H*α) * Real.exp (H*d)) :=
      add_le_add (le_mul_of_one_le_right (abs_nonneg _) he') hi
    _ = |x| * (1+K*Real.exp (H*α)) * Real.exp (H*d) := by ring
    _ ≤ ((1+|α|/δ)*d) * (1+K*Real.exp (H*α)) * Real.exp (H*d) := by gcongr
    _ = _ := by dsimp only [d,x]; ring

variable {F : DirichletFrequency} {a : ℕ → ℂ} {C : ℝ}

/-- Uniform convergence on the whole unbounded region separated from
the growth line by a fixed positive distance. -/
theorem tendstoUniformlyOn_exponentialRegion
    (hC : 0 ≤ C) (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hδ : 0 < δ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    TendstoUniformlyOn (fun N s => F.partialSum a s N) (F.sum a) atTop
      (exponentialRegion s₀ K H ∩ {s : ℂ | s₀.re + α + δ ≤ s.re}) := by
  apply tendstoUniformlyOn_of_summatory_bound (K := (1+|α|/δ) * (1+K*Real.exp (H*α)))
    hC h hδ hH (by positivity)
  intro s hs
  have hr : s₀.re + α + δ ≤ s.re := hs.2
  exact ⟨by rw [sub_re]; linarith,norm_sub_le_of_mem_exponentialRegion hδ hK hH hs.1 hr⟩

/-- The same uniform convergence holds with a continuously varying real cutoff. -/
theorem tendstoUniformlyOn_summatory_exponentialRegion
    (hC : 0 ≤ C) (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hδ : 0 < δ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    TendstoUniformlyOn (fun u s => F.summatory a s u) (F.sum a) atTop
      (exponentialRegion s₀ K H ∩ {s : ℂ | s₀.re + α + δ ≤ s.re}) := by
  have ht := tendstoUniformlyOn_exponentialRegion hC h hδ hK hH
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  exact fun ε hε => F.tendsto_count_atTop.eventually (ht ε hε)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
