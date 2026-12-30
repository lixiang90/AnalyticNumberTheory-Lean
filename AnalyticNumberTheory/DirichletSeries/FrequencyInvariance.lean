import AnalyticNumberTheory.DirichletSeries.CoefficientChanges
import AnalyticNumberTheory.DirichletSeries.FrequencyDerivatives
import AnalyticNumberTheory.DirichletSeries.FrequencyRayIntegral

/-! # Invariance of the abscissae under integration and differentiation -/

noncomputable section
open Complex Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency) (a : ℕ → ℂ)

private theorem freq_ne_zero {n : ℕ} (hn : 0 < n) : (F n : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (F.nonneg_zero.trans_lt (F.strictMono hn)).ne'

private theorem abscissa_mul_frequency_le :
    F.abscissa (fun n => (F n : ℂ) * a n) ≤ F.abscissa a := by
  rw [← F.abscissa_neg (fun n => (F n : ℂ) * a n)]
  simpa only [pow_one,neg_mul,Pi.neg_def] using F.abscissa_frequencyPower_le a 1

/-- Dividing by the frequency preserves the ordered abscissa. A possible
zero frequency is harmless because a finite change cannot affect the abscissa. -/
theorem abscissa_divFrequency : F.abscissa (F.divFrequency a) = F.abscissa a := by
  refine le_antisymm ?_ ?_
  · let b (n : ℕ) := if n = 0 then 0 else a n
    have he : a =ᶠ[atTop] b := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [b,hn.ne']
    have hd : F.divFrequency a =ᶠ[atTop] F.divFrequency b := by
      filter_upwards [he] with n hn
      simp only [divFrequency,hn]
    rw [F.abscissa_congr hd,F.abscissa_congr he]
    apply EReal.le_of_forall_lt_iff_le.mp
    intro σ hσ
    have hs := convergesAt_of_abscissa_lt (F := F) (a := b) (s := (σ:ℂ)) hσ
    exact abscissa_le_re (hs.divFrequency (by simp [b]))
  · refine le_trans ?_ (F.abscissa_mul_frequency_le (F.divFrequency a))
    apply le_of_eq
    apply F.abscissa_congr
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [divFrequency,mul_div_cancel₀ _ (F.freq_ne_zero hn)]

/-- Multiplication by the frequency has the same inverse up to the first coefficient. -/
theorem abscissa_mul_frequency :
    F.abscissa (fun n => (F n : ℂ) * a n) = F.abscissa a := by
  rw [← F.abscissa_divFrequency (fun n => (F n : ℂ) * a n)]
  apply F.abscissa_congr
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [divFrequency,mul_div_cancel_left₀ _ (F.freq_ne_zero hn)]

/-- All termwise derivatives have exactly the original ordered abscissa,
including the two possible infinite abscissae. -/
theorem abscissa_frequencyPower (k : ℕ) :
    F.abscissa (fun n => (-(F n : ℂ))^k * a n) = F.abscissa a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (fun n => (-(F n : ℂ))^(k+1) * a n) =
        -(fun n => (F n : ℂ) * ((-(F n : ℂ))^k * a n)) := by
      funext n
      simp only [Pi.neg_apply,pow_succ',mul_assoc,neg_mul]
    rw [he,F.abscissa_neg,F.abscissa_mul_frequency,ih]

/-- Dividing by the frequency also preserves the absolute abscissa. -/
theorem absoluteAbscissa_divFrequency :
    F.absoluteAbscissa (F.divFrequency a) = F.absoluteAbscissa a := by
  rw [absoluteAbscissa_eq_abscissa_norm,absoluteAbscissa_eq_abscissa_norm,
    ← F.abscissa_divFrequency (fun n => (‖a n‖ : ℂ))]
  congr 1
  funext n
  simp [divFrequency,Real.norm_of_nonneg (F.nonneg n)]

/-- All termwise derivatives have exactly the original absolute abscissa. -/
theorem absoluteAbscissa_frequencyPower (k : ℕ) :
    F.absoluteAbscissa (fun n => (-(F n : ℂ))^k * a n) = F.absoluteAbscissa a := by
  rw [absoluteAbscissa_eq_abscissa_norm,absoluteAbscissa_eq_abscissa_norm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih,← F.abscissa_mul_frequency (fun n => (‖(-(F n : ℂ))^k * a n‖ : ℂ))]
    congr 1
    funext n
    rw [pow_succ',mul_assoc,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (F.nonneg n),
      Complex.ofReal_mul]

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
