import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData
import AnalyticNumberTheory.AnalyticTools.Gamma.InfiniteProducts

/-! # Weierstrass products with variable primary factors -/

noncomputable section
open Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {ι : Type*}

/-- Product of primary factors, with the degree chosen separately at each index. -/
def weierstrassProduct (a : ι → ℂ) (p : ι → ℕ) (z : ℂ) : ℂ :=
  ∏' i, weierstrassPrimaryFactor (p i) (z / a i)

/-- With a common degree this is the usual canonical product. -/
theorem weierstrassProduct_const (a : ℕ → ℂ) (q : ℕ) :
    weierstrassProduct a (fun _ => q) = canonicalProduct a q := rfl

/-- The normalization at the origin is independent of the degrees. -/
@[simp] theorem weierstrassProduct_zero (a : ι → ℂ) (p : ι → ℕ) :
    weierstrassProduct a p 0 = 1 := by
  simp [weierstrassProduct, weierstrassPrimaryFactor_at_zero]

variable {a : ι → ℂ} {p : ι → ℕ}

/-- A single summable majorant controls all but finitely many increments
on a given compact set. The constant in the primary factor bound is independent
of its degree. -/
theorem WeierstrassData.compact_bound (H : WeierstrassData a p) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ᶠ i in cofinite, ∀ z ∈ K,
      ‖weierstrassPrimaryFactor (p i) (z / a i) - 1‖ ≤ u i := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (id : ℂ → ℂ) K)
  let R := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨_,(H.summable R hR).mul_left 2,?_⟩
  filter_upwards [H.tendsto_norm.eventually_ge_atTop (2*R)] with i hi
  intro z hz
  have hzR : ‖z‖ ≤ R := (hB z hz).trans (le_max_left _ _)
  have hd : ‖z/a i‖ ≤ R / ‖a i‖ := by
    rw [norm_div]
    exact div_le_div_of_nonneg_right hzR (norm_nonneg _)
  have hh : R / ‖a i‖ ≤ 1/2 :=
    (div_le_iff₀ (norm_pos_iff.mpr (H.ne_zero i))).mpr (by linarith)
  exact (norm_weierstrassPrimaryFactor_sub_one_le (p i) (hd.trans hh)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) zero_le_two)

/-- Absolute convergence of the increments at each point. -/
theorem WeierstrassData.summable_norm_sub_one (H : WeierstrassData a p) (z : ℂ) :
    Summable (fun i => ‖weierstrassPrimaryFactor (p i) (z / a i) - 1‖) := by
  obtain ⟨u, hu, he⟩ := H.compact_bound (isCompact_singleton (x := z))
  apply hu.of_norm_bounded_eventually
  filter_upwards [he] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hi z (mem_singleton z)

/-- Pointwise convergence over arbitrary finite subsets of the index family. -/
theorem WeierstrassData.multipliable (H : WeierstrassData a p) (z : ℂ) :
    Multipliable (fun i => weierstrassPrimaryFactor (p i) (z / a i)) :=
  Gamma.multipliable_of_summable_norm_sub_one (H.summable_norm_sub_one z)

/-- Uniform convergence of the product on any compact subset of the plane. -/
theorem WeierstrassData.hasProdUniformlyOn (H : WeierstrassData a p) {K : Set ℂ}
    (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z => weierstrassPrimaryFactor (p i) (z / a i))
      (weierstrassProduct a p) K := by
  obtain ⟨u,hu,hb⟩ := H.compact_bound hK
  have hc (i : ι) : ContinuousOn (fun z => weierstrassPrimaryFactor (p i) (z / a i) - 1) K :=
    (((continuous_weierstrassPrimaryFactor _).comp (continuous_id.div_const _)).sub
      continuous_const).continuousOn
  have he := Gamma.hasProdUniformlyOn_one_add_of_compact hK hu hb hc
  simp only [add_sub_cancel] at he
  exact he

/-- Local uniform convergence on the entire complex plane. -/
theorem WeierstrassData.hasProdLocallyUniformlyOn (H : WeierstrassData a p) :
    HasProdLocallyUniformlyOn (fun i z => weierstrassPrimaryFactor (p i) (z / a i))
      (weierstrassProduct a p) univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK => H.hasProdUniformlyOn hK

/-- The Weierstrass product defines an entire function without a growth assumption. -/
theorem WeierstrassData.differentiable (H : WeierstrassData a p) :
    Differentiable ℂ (weierstrassProduct a p) :=
  differentiableOn_univ.mp (Gamma.differentiableOn_tprod isOpen_univ
    (fun i => ((differentiable_weierstrassPrimaryFactor (p i)).comp
      (differentiable_id.div_const (a i))).differentiableOn)
    H.hasProdLocallyUniformlyOn.multipliableLocallyUniformlyOn)

/-- The product vanishes precisely at the prescribed points. -/
theorem WeierstrassData.eq_zero_iff (H : WeierstrassData a p) (z : ℂ) :
    weierstrassProduct a p z = 0 ↔ ∃ i, z = a i := by
  rw [weierstrassProduct, Gamma.tprod_eq_zero_iff_exists_eq_zero (H.summable_norm_sub_one z)]
  exact exists_congr fun i => (weierstrassPrimaryFactor_eq_zero_iff _ _).trans
    (div_eq_one_iff_eq (H.ne_zero i))

/-- Any subfamily and its complement can be separated as two entire factors. -/
theorem WeierstrassData.split (H : WeierstrassData a p) (S : Set ι) :
    weierstrassProduct a p = fun z =>
      weierstrassProduct (fun i : S => a i) (fun i : S => p i) z *
      weierstrassProduct (fun i : (Sᶜ : Set ι) => a i) (fun i : (Sᶜ : Set ι) => p i) z := by
  funext z
  exact (Multipliable.tprod_mul_tprod_compl (s := S)
    (f := fun i => weierstrassPrimaryFactor (p i) (z / a i))
    ((H.subtype S).multipliable z) ((H.subtype Sᶜ).multipliable z)).symm

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
