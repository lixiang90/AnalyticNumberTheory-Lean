import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicDilates

/-! # Logarithmic averages with an upper cutoff on the dilation kernel -/

noncomputable section
open Real Finset MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A finite upper cutoff of the kernel only requires integrability of its
moments on (0,Y]. The mass and the logarithmic correction are both truncated. -/
theorem abs_truncated_smoothed_logarithmic_mean {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (w₀ : w 0 = 0)
    {C K δ : ℝ} (hK : 0 ≤ K)
    (hW : ∀ {v : ℝ}, 0 < v → |(∑ n ∈ Icc 1 ⌊v⌋₊, w n) - log v - C| ≤ K*v^(-δ))
    {D : ℝ → ℝ} {Y : ℝ} (hD : IntegrableOn D (Set.Ioc 0 Y))
    (hL : IntegrableOn (fun t : ℝ => |log t| * |D t|) (Set.Ioc 0 Y))
    (hP : IntegrableOn (fun t : ℝ => t^δ * |D t|) (Set.Ioc 0 Y))
    {x : ℝ} (hx : 0 < x)
    (hs : Summable (fun n : ℕ => w n * ∫ t in Set.Ioc 0 (min (x/n) Y), D t)) :
    |(∑' n : ℕ, w n * ∫ t in Set.Ioc 0 (min (x/n) Y), D t) -
      ((log x+C)*(∫ t in Set.Ioc 0 Y, D t) - ∫ t in Set.Ioc 0 Y, log t * D t)| ≤
        (K*x^(-δ)) * ∫ t in Set.Ioc 0 Y, t^δ * |D t| := by
  let T := (Set.Iic Y).indicator D
  have hi {g : ℝ → ℝ} (hh : IntegrableOn g (Set.Ioc 0 Y)) :
      IntegrableOn ((Set.Iic Y).indicator g) (Set.Ioi 0) := by
    rwa [integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet, Set.inter_comm, Set.Ioi_inter_Iic]
  have hcut (g : ℝ → ℝ) :
      (fun t => g t * |T t|) = (Set.Iic Y).indicator (fun t => g t * |D t|) := by
    funext t
    by_cases ht : t ∈ Set.Iic Y <;> simp [T, ht]
  have hlog : (fun t => log t * T t) = (Set.Iic Y).indicator (fun t => log t * D t) := by
    funext t
    by_cases ht : t ∈ Set.Iic Y <;> simp [T, ht]
  have hrow (v : ℝ) : (∫ t in Set.Ioc 0 v, T t) = ∫ t in Set.Ioc 0 (min v Y), D t := by
    dsimp only [T]
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]
  have hL' : IntegrableOn (fun t => |log t| * |T t|) (Set.Ioi 0) := by rw [hcut]; exact hi hL
  have hP' : IntegrableOn (fun t : ℝ => t^δ * |T t|) (Set.Ioi 0) := by rw [hcut]; exact hi hP
  have H := abs_smoothed_logarithmic_mean_mass hw w₀ hK hW (hi hD) hL' hP' hx
    (hs.congr (fun d => by rw [hrow]))
  simpa only [hrow, hlog, hcut, T, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic] using H

end AnalyticNumberTheory.AnalyticTools.Summation
