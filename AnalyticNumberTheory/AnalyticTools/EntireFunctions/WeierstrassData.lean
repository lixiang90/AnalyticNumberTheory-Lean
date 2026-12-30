import AnalyticNumberTheory.AnalyticTools.EntireFunctions.Order

/-! # Choosing the degrees of the factors of a Weierstrass product -/

noncomputable section
open Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {ι : Type*}

/-- A family of nonzero points and degrees for which the primary factors
converge normally. The index type can be finite, and points may be repeated. -/
structure WeierstrassData (a : ι → ℂ) (p : ι → ℕ) : Prop where
  /-- Zeros at the origin are accounted for by a separate monomial. -/
  ne_zero : ∀ i, a i ≠ 0
  /-- The majorant series on each disk converges. -/
  summable : ∀ R : ℝ, 0 < R → Summable (fun i => (R / ‖a i‖) ^ (p i + 1))

variable {a : ι → ℂ} {p : ι → ℕ}

/-- The disk majorants force all but finitely many points to lie
outside each bounded disk. -/
theorem WeierstrassData.tendsto_norm (H : WeierstrassData a p) :
    Tendsto (fun i => ‖a i‖) cofinite atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  have hR : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [(H.summable _ hR).tendsto_cofinite_zero.eventually
    (Iio_mem_nhds zero_lt_one)] with i hi
  by_contra! h
  have he : 1 ≤ max R 1 / ‖a i‖ :=
    (one_le_div (norm_pos_iff.mpr (H.ne_zero i))).mpr (h.le.trans (le_max_left _ _))
  exact (not_lt_of_ge (one_le_pow₀ he)) hi

/-- Each point occurs only finitely many times. -/
theorem WeierstrassData.finite_fiber (H : WeierstrassData a p) (z : ℂ) :
    {i | a i = z}.Finite := by
  have he := H.tendsto_norm.eventually_gt_atTop ‖z‖
  refine (mem_cofinite.mp he).subset ?_
  intro i hi
  change ¬ ‖z‖ < ‖a i‖
  rw [show a i = z from hi]
  exact lt_irrefl _

/-- Restricting the index family preserves the majorant criterion. -/
theorem WeierstrassData.subtype (H : WeierstrassData a p) (S : Set ι) :
    WeierstrassData (fun i : S => a i) (fun i : S => p i) :=
  ⟨fun i => H.ne_zero i, fun R hR => (H.summable R hR).subtype (· ∈ S)⟩

/-- For any injective numbering of a locally finite family one can take
the number itself as the degree. The majorant is eventually geometric. -/
theorem weierstrassData_of_injective (ha : ∀ i, a i ≠ 0)
    (ht : Tendsto (fun i => ‖a i‖) cofinite atTop) (hp : Function.Injective p) :
    WeierstrassData a p := by
  refine ⟨ha, fun R hR => ?_⟩
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp_injective hp
  apply (hs.mul_right (1/2)).of_norm_bounded_eventually
  filter_upwards [ht.eventually_ge_atTop (2*R)] with i hi
  have hd : R / ‖a i‖ ≤ 1/2 :=
    (div_le_iff₀ (norm_pos_iff.mpr (ha i))).mpr (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [Function.comp_apply, pow_succ] using
    pow_le_pow_left₀ (by positivity) hd (p i+1)

/-- A locally finite family of nonzero points admits suitable degrees
without any assumption of finite convergence exponent or a chosen enumeration. -/
theorem exists_weierstrassData (ha : ∀ i, a i ≠ 0)
    (ht : Tendsto (fun i => ‖a i‖) cofinite atTop) : ∃ p, WeierstrassData a p := by
  have hct : Countable ι := by
    rw [← countable_univ_iff]
    have hfin (n : ℕ) : ({i | (n:ℝ) < ‖a i‖}ᶜ : Set ι).Finite :=
      mem_cofinite.mp (ht.eventually_gt_atTop n)
    refine (Set.countable_iUnion fun n => (hfin n).countable).mono ?_
    intro i _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖a i‖
    exact mem_iUnion.mpr ⟨n, not_lt.mpr hn.le⟩
  obtain ⟨p,hp⟩ := Countable.exists_injective_nat ι
  exact ⟨p,weierstrassData_of_injective ha ht hp⟩

/-- For a sequence tending in norm to infinity the degree n always works
at the zero with index n, including a degree-zero first factor. -/
theorem weierstrassData_degree_index {b : ℕ → ℂ} (hb : ∀ n, b n ≠ 0)
    (ht : Tendsto (fun n => ‖b n‖) atTop atTop) : WeierstrassData b id :=
  weierstrassData_of_injective hb (by simpa only [Nat.cofinite_eq_atTop] using ht)
    Function.injective_id

/-- A convergent inverse power sum permits a single fixed degree. -/
theorem weierstrassData_const (ha : ∀ i, a i ≠ 0) {q : ℕ}
    (hs : Summable (fun i => ‖a i‖ ^ (-((q+1:ℕ):ℝ)))) :
    WeierstrassData a (fun _ => q) := by
  refine ⟨ha, fun R _ => (hs.mul_left (R^(q+1))).congr fun i => ?_⟩
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_pow, div_eq_mul_inv]

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
