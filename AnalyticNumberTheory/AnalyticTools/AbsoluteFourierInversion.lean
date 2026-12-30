import AnalyticNumberTheory.AnalyticTools.FourierPlancherel

/-! # Continuous representatives and the obstruction from a jump -/

noncomputable section
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped Topology ContDiff
namespace AnalyticNumberTheory.AnalyticTools

/-- The full inverse Fourier integral defines a continuous function
whenever the frequency-side function is integrable. -/
theorem continuous_inverse_fourier {F : ℝ → ℂ} (hF : Integrable F) :
    Continuous (𝓕⁻ F) := by
  have he : 𝓕⁻ F = fun x => 𝓕 F (-x) := funext (Real.fourierInv_eq_fourier_neg F)
  rw [he]
  exact (fourier_integral_properties hF).2.1.comp continuous_neg

/-- L¹ inversion almost everywhere. Testing against smooth compactly
supported functions allows the input to be an arbitrary representative
of its equivalence class. -/
theorem fourier_inverse_ae_eq {f : ℝ → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hneg : Integrable (fun t : ℝ => 𝓕 f (-t)) := by
    simpa only [neg_one_mul] using hF.comp_mul_left' (by norm_num : (-1:ℝ) ≠ 0)
  have htest (g : 𝓢(ℝ, ℂ)) :
      (∫ x, g x * 𝓕⁻ (𝓕 f) x) = ∫ x, g x * f x := by
    rw [Real.fourierInv_eq_fourier_comp_neg,← integral_fourier_mul_eq g.integrable hneg]
    calc
      _ = (∫ t, 𝓕⁻ g t * 𝓕 f t) := by
        rw [← integral_neg_eq_self (f := fun t => 𝓕⁻ g t * 𝓕 f t)]
        simp only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg]
      _ = _ := by
        rw [← integral_fourier_mul_eq (𝓕⁻ g).integrable hf]
        simp only [← SchwartzMap.fourier_coe,FourierTransform.fourier_fourierInv_eq]
  apply ae_eq_of_integral_contDiff_smul_eq (continuous_inverse_fourier hF).locallyIntegrable
    hf.locallyIntegrable
  intro g hd hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hd' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa [Complex.real_smul] using htest (hc'.toSchwartzMap hd')

/-- The inverse integral equals any limit of f along a nonempty open
side at x. In particular, the value assigned to f at x is irrelevant. -/
theorem fourier_inverse_eq_of_tendsto {f : ℝ → ℂ} {x : ℝ} {L : ℂ} {s : Set ℝ}
    [NeBot (𝓝[s] x)] (hf : Integrable f) (hF : Integrable (𝓕 f)) (hs : IsOpen s)
    (h : Tendsto f (𝓝[s] x) (𝓝 L)) : 𝓕⁻ (𝓕 f) x = L := by
  refine tendsto_nhds_unique_of_frequently_eq
    (((continuous_inverse_fourier hF).tendsto x).mono_left nhdsWithin_le_nhds) h ?_
  intro hn
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hn)
  have hne : (U ∩ s).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx))
      (self_mem_nhdsWithin : s ∈ 𝓝[s] x))
  apply (ho.inter hs).measure_ne_zero volume hne
  exact measure_mono_null (fun y hy => (hU hy.1) hy.2)
    (ae_iff.mp (fourier_inverse_ae_eq hf hF))

/-- A genuine jump rules out absolute integrability of the transform.
Neither local bounded variation nor a specified value at x is required. -/
theorem not_integrable_fourier_of_jump {f : ℝ → ℂ} {x : ℝ} {L R : ℂ} (hf : Integrable f)
    (hl : Tendsto f (𝓝[<] x) (𝓝 L)) (hr : Tendsto f (𝓝[>] x) (𝓝 R)) (hne : L ≠ R) :
    ¬ Integrable (𝓕 f) := by
  intro hF
  exact hne ((fourier_inverse_eq_of_tendsto hf hF isOpen_Iio hl).symm.trans
    (fourier_inverse_eq_of_tendsto hf hF isOpen_Ioi hr))

end AnalyticNumberTheory.AnalyticTools
