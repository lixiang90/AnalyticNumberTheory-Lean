import AnalyticNumberTheory.DirichletSeries.DoubleLogarithmic
import AnalyticNumberTheory.DirichletSeries.AlternatingAmplitude

/-! # Alternating powers at double logarithmic frequencies -/

noncomputable section
open Complex Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {a : ℕ → ℂ} {F : DirichletFrequency} {s : ℂ} {p : ℝ}

/-- A constant change of sign preserves ordered convergence. -/
theorem ConvergesAt.neg (hc : F.ConvergesAt a s) : F.ConvergesAt (-a) s := by
  refine ⟨-F.sum a s,?_⟩
  have he : F.partialSum (-a) s = fun n => -F.partialSum a s n := by
    funext n
    simp only [partialSum,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [he]
  exact hc.tendsto.neg

/-- Alternating coefficients (-1)^m/m^p with m beginning at three. -/
def alternatingPower (p : ℝ) (n : ℕ) : ℂ :=
  (-1:ℂ)^(n+3) * ((((n+3:ℕ):ℝ)^(-p):ℝ):ℂ)

/-- The alternating powers have the required power law for the modulus test. -/
theorem norm_alternatingPower (p : ℝ) (n : ℕ) :
    ‖alternatingPower p n‖ = ((n+3:ℕ):ℝ)^(-p) := by
  rw [alternatingPower,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Positive powers of m dominate arbitrary powers of log m in the
first omitted term estimate. -/
theorem eventually_power_le_exp_doubleLogarithmic (hp : 0 < p) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ((n+3:ℕ):ℝ)^(-p) ≤ Real.exp (r*doubleLogarithmic n) := by
  filter_upwards [(tendsto_add_atTop_nat 3).eventually
    (eventually_log_power_le hp (-r))] with n hn
  have h : 1 < ((n+3:ℕ):ℝ) := by exact_mod_cast (show 1 < n+3 by omega)
  have hl := Real.log_pos h
  rw [exp_doubleLogarithmic,Real.rpow_neg (by positivity)]
  rw [Real.rpow_neg hl.le] at hn
  exact (inv_le_comm₀ (by positivity) (by positivity)).mp hn

/-- For positive p, alternating m^(-p) gives ordered convergence everywhere
at frequency log log m, even when the absolute convergence set is empty. -/
theorem alternatingPower_abscissa (hp : 0 < p) :
    doubleLogarithmic.abscissa (alternatingPower p) = ⊥ := by
  let w (n : ℕ) := ((n+3:ℕ):ℝ)^(-p)
  have hw : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((i+3:ℕ):ℝ))
      (by exact_mod_cast Nat.add_le_add_right hij 3) (neg_nonpos.mpr hp.le)
  have ht : Tendsto w atTop (𝓝 0) := (tendsto_rpow_neg_atTop hp).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  have ha := doubleLogarithmic.abscissa_alternatingWeight_eq_bot hw ht
    (eventually_power_le_exp_doubleLogarithmic hp)
  have he : alternatingPower p = -alternatingWeight w := by
    funext n
    simp [alternatingPower,alternatingWeight,w,pow_add,show (-1:ℂ)^3 = -1 by norm_num]
  rw [he,abscissa_eq_bot_iff]
  exact fun s => (abscissa_eq_bot_iff.mp ha s).neg

/-- For 0 < p < 1 the series converges everywhere in order and nowhere absolutely. -/
theorem alternatingPower_abscissae_of_lt_one (hp : 0 < p) (hp' : p < 1) :
    doubleLogarithmic.abscissa (alternatingPower p) = ⊥ ∧
    doubleLogarithmic.absoluteAbscissa (alternatingPower p) = ⊤ :=
  ⟨alternatingPower_abscissa hp,
    doubleLogarithmic_absoluteAbscissa_eq_top hp' (norm_alternatingPower p)⟩

/-- Harmonic amplitudes give ordered abscissa minus infinity and absolute abscissa one. -/
theorem alternatingPower_one_abscissae :
    doubleLogarithmic.abscissa (alternatingPower 1) = ⊥ ∧
    doubleLogarithmic.absoluteAbscissa (alternatingPower 1) = 1 :=
  ⟨alternatingPower_abscissa zero_lt_one,
    doubleLogarithmic_absoluteAbscissa_eq_one (norm_alternatingPower 1)⟩

/-- Positive powers above one give absolute and ordered convergence everywhere. -/
theorem alternatingPower_abscissae_of_one_lt (hp : 1 < p) :
    doubleLogarithmic.abscissa (alternatingPower p) = ⊥ ∧
    doubleLogarithmic.absoluteAbscissa (alternatingPower p) = ⊥ :=
  ⟨alternatingPower_abscissa (zero_lt_one.trans hp),
    doubleLogarithmic_absoluteAbscissa_eq_bot hp (norm_alternatingPower p)⟩

/-- A negative power parameter gives growing amplitudes. Every fixed
logarithmic weight then fails the term test. -/
theorem alternatingPower_not_convergesAt_of_neg (hp : p < 0) (s : ℂ) :
    ¬ doubleLogarithmic.ConvergesAt (alternatingPower p) s := by
  intro hc
  have ht := hc.tendsto_term_zero.norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1)
  obtain ⟨n,hn,hb⟩ := (ht.and
    (eventually_power_le_exp_doubleLogarithmic (neg_pos.mpr hp) (-s.re))).exists
  simp only [norm_mul,norm_alternatingPower,norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,
    mul_zero,sub_zero] at hn
  have hpos : 0 < ((n+3:ℕ):ℝ) ^ (-p) := by positivity
  rw [Real.rpow_neg (by positivity)] at hb
  rw [mul_comm] at hn
  exact hn.not_ge ((inv_le_iff_one_le_mul₀ hpos).mp hb)

/-- Growing alternating powers give both abscissae equal to plus infinity. -/
theorem alternatingPower_abscissae_of_neg (hp : p < 0) :
    doubleLogarithmic.abscissa (alternatingPower p) = ⊤ ∧
    doubleLogarithmic.absoluteAbscissa (alternatingPower p) = ⊤ :=
  ⟨abscissa_eq_top_iff.mpr (alternatingPower_not_convergesAt_of_neg hp),
    doubleLogarithmic_absoluteAbscissa_eq_top (hp.trans zero_lt_one) (norm_alternatingPower p)⟩

/-- At parameter zero the amplitude is constant. The ordered abscissa is
zero and the absolute abscissa is infinite. -/
theorem alternatingPower_zero_abscissae :
    doubleLogarithmic.abscissa (alternatingPower 0) = 0 ∧
    doubleLogarithmic.absoluteAbscissa (alternatingPower 0) = ⊤ := by
  have he : alternatingPower 0 = -(fun n : ℕ => (-1:ℂ)^n) := by
    funext n
    simp [alternatingPower,pow_add,show (-1:ℂ)^3 = -1 by norm_num]
  refine ⟨abscissa_eq_iff_threshold.mpr ⟨fun σ hσ => ?_,fun σ hσ hc => ?_⟩,
    doubleLogarithmic_absoluteAbscissa_eq_top zero_lt_one (norm_alternatingPower 0)⟩
  · rw [he]
    exact ((doubleLogarithmic.alternating_convergesAt_iff σ).mpr (EReal.coe_pos.mp hσ)).neg
  · have h : σ < 0 := by exact_mod_cast hσ
    exact h.not_gt (hc.re_pos_of_norm_one (fun n => by simp [norm_alternatingPower]))

/-- The square-root example has the two opposite infinite abscissae. -/
theorem alternatingPower_half_abscissae :
    doubleLogarithmic.abscissa (alternatingPower (1/2)) = ⊥ ∧
    doubleLogarithmic.absoluteAbscissa (alternatingPower (1/2)) = ⊤ :=
  alternatingPower_abscissae_of_lt_one (by norm_num) (by norm_num)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
