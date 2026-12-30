import AnalyticNumberTheory.AnalyticTools.Summation.ImproperFourier

/-! # Uniform truncation of translated improper integrals -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {K : Set ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}

/-- A limit with independent endpoints is uniform under translating the
integrand by any shift in a fixed compact set. -/
theorem tendstoUniformlyOn_intervalIntegral_translate {m : E}
    (hf : Tendsto (fun p : ℝ × ℝ => ∫ t in p.1..p.2, F t) (atBot ×ˢ atTop) (𝓝 m))
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x => ∫ t in a i..b i, F (t+x)) (fun _ => m) l K := by
  obtain ⟨u, hu⟩ := hK.bddAbove
  obtain ⟨v, hv⟩ := hK.bddBelow
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hf ε hε)
  obtain ⟨A,hA⟩ := eventually_atBot.mp hP
  obtain ⟨B,hB⟩ := eventually_atTop.mp hQ
  filter_upwards [ha.eventually (eventually_le_atBot (A-u)),
    hb.eventually (eventually_ge_atTop (B-v))] with i hi hj
  intro x hx
  rw [intervalIntegral.integral_comp_add_right, dist_comm]
  exact hPQ (hA (a i+x) (by linarith [hu hx])) (hB (b i+x) (by linarith [hv hx]))

/-- Uniform truncation on compact sets of shifts for a Bochner integrable function. -/
theorem tendstoUniformlyOn_integral_translate (hf : Integrable F)
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x => ∫ t in a i..b i, F (t+x)) (fun _ => ∫ t, F t) l K :=
  tendstoUniformlyOn_intervalIntegral_translate
    (intervalIntegral_tendsto_integral hf tendsto_fst tendsto_snd) ha hb hK

variable {f g h : ℝ → ℂ} {L R : ℂ}

/-- The convergent improper integral of the original function can be
truncated uniformly on compact sets of shifts. -/
theorem tendstoUniformlyOn_improper_translate (H : ImproperFourierHypotheses f g h L R)
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x => ∫ t in a i..b i, f (t+x)) (fun _ => L+R) l K :=
  tendstoUniformlyOn_intervalIntegral_translate
    (tendsto_improper_integral H tendsto_fst tendsto_snd) ha hb hK

/-- The translated improper Fourier integrals converge uniformly in
the shift on compact sets for each fixed real frequency. -/
theorem tendstoUniformlyOn_improper_fourier_translate (H : ImproperFourierHypotheses f g h L R)
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) (hK : IsCompact K) (ξ : ℝ) :
    TendstoUniformlyOn (fun i x => ∫ t in a i..b i, fourierWave ξ t * f (t+x))
      (fun x => exp (fourierMultiplier ξ * x) * secondDerivativeTransform (L+R) h ξ) l K := by
  have hu := tendstoUniformlyOn_intervalIntegral_translate
    (F := fun t => fourierWave ξ t * f t)
    (tendsto_improper_fourier H tendsto_fst tendsto_snd ξ) ha hb hK
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with i hi
  intro x hx
  have he : (∫ t in a i..b i, fourierWave ξ t * f (t+x)) =
      exp (fourierMultiplier ξ * x) * (∫ t in a i..b i, fourierWave ξ (t+x) * f (t+x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [fourierWave]
    rw [← mul_assoc, ← exp_add, ofReal_add]
    ring_nf
  rw [he, dist_eq_norm, ← mul_sub, norm_mul,
    show fourierMultiplier ξ * x = ((2 * Real.pi * ξ * x:ℝ):ℂ) * I by
      unfold fourierMultiplier; push_cast; ring, norm_exp_ofReal_mul_I, one_mul,
    ← dist_eq_norm]
  exact hi x hx

end AnalyticNumberTheory.AnalyticTools.Summation
