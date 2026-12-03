import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Group.Integral

/-! # Shifted Mellin tails of bounded measurable functions -/

noncomputable section
open Set Complex MeasureTheory Filter Asymptotics
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- The shifted Mellin integral of a bounded measurable function, truncated at x. -/
def shiftedMellinTail (f : ℝ→ℂ) (a x : ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi x,f t*((t+a:ℝ):ℂ)^(s-1)

/-- If x+a is positive, the shifted Mellin integral of a bounded measurable coefficient
converges absolutely and is holomorphic in the whole open left half-plane. -/
theorem shiftedMellinTail_of_bounded {f : ℝ→ℂ} {a x M : ℝ} (hx : 0<x+a)
    (hf : Measurable f) (hM : ∀ t, ‖f t‖≤M) {s : ℂ} (hs : s.re<0) :
    IntegrableOn (fun t : ℝ => f t*((t+a:ℝ):ℂ)^(s-1)) (Ioi x) ∧
      DifferentiableAt ℂ (shiftedMellinTail f a x) s := by
  let g := (Ioi (x+a)).indicator (fun v : ℝ => f (v-a))
  have hM₀ := (norm_nonneg (f 0)).trans (hM 0)
  have hg (v : ℝ) : ‖g v‖≤M := by
    by_cases hv : x+a<v
    · simpa [g,hv] using hM (v-a)
    · simp [g,hv,hM₀]
  have hm : Measurable g := (hf.comp (measurable_id.sub_const a)).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    ((locallyIntegrable_const M).mono hm.aestronglyMeasurable
      (Eventually.of_forall (fun v => (hg v).trans (le_abs_self M)))).locallyIntegrableOn _
  have htop : g =O[atTop] (fun v : ℝ => v^(-(0:ℝ))) := by
    apply IsBigO.of_bound M
    exact Eventually.of_forall fun v => by simpa using hg v
  have hzero : g =O[𝓝[>] 0] (fun v : ℝ => v^(-(s.re-1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT hx] with v hv
    simp [g,not_lt.mpr hv.2.le]
  have hmell := mellinConvergent_of_isBigO_rpow hloc htop hs hzero (by linarith : s.re-1<s.re)
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop hs hzero (by linarith : s.re-1<s.re)
  let τ := fun v : ℝ => v-a
  have hτ : MeasurePreserving τ volume volume := measurePreserving_sub_right volume a
  have hemb : MeasurableEmbedding τ := measurableEmbedding_subRight a
  have hset : τ ⁻¹' Ioi x = Ioi (x+a) := by ext v;change (x<v-a) ↔ x+a<v;constructor <;> intro h <;> linarith
  have hh (z : ℂ) : (fun v : ℝ => (v:ℂ)^(z-1) • g v) =
      (Ioi (x+a)).indicator (fun v : ℝ => f (v-a)*(v:ℂ)^(z-1)) := by
    funext v;by_cases hv : x+a<v <;> simp [g,hv,smul_eq_mul,mul_comm]
  have hfun (z : ℂ) : (fun u : ℝ => f u*((u+a:ℝ):ℂ)^(z-1)) ∘ τ =
      (fun v : ℝ => f (v-a)*(v:ℂ)^(z-1)) := by funext v;simp [τ]
  constructor
  · rw [←hτ.integrableOn_comp_preimage hemb,hset,hfun]
    rwa [MellinConvergent,hh,integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      inter_eq_left.mpr (Ioi_subset_Ioi hx.le)] at hmell
  · have he : mellin g=shiftedMellinTail f a x := by
      funext z
      rw [mellin,hh,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hx.le),
        ←hset,←hfun,shiftedMellinTail]
      exact hτ.setIntegral_preimage_emb hemb (fun t : ℝ => f t*((t+a:ℝ):ℂ)^(z-1)) (Ioi x)
    rwa [←he]

end AnalyticNumberTheory.AnalyticTools
