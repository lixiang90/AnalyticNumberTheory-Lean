import AnalyticNumberTheory.DirichletSeries.CahenAbsolute

/-! # Finite modifications and signs of general Dirichlet coefficients -/

noncomputable section
open Complex Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a b : ℕ → ℂ} {s : ℂ}

/-- A constant change of sign preserves ordered convergence. -/
theorem ConvergesAt.neg (hc : F.ConvergesAt a s) : F.ConvergesAt (-a) s := by
  refine ⟨-F.sum a s,?_⟩
  have he : F.partialSum (-a) s = fun n => -F.partialSum a s n := by
    funext n
    simp only [partialSum,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [he]
  exact hc.tendsto.neg

/-- From any cutoff beyond which the coefficients agree, the difference
of the two partial sums is independent of the upper index. -/
theorem partialSum_sub_const_of_tail_eq (F : DirichletFrequency) (s : ℂ)
    {m : ℕ} (h : ∀ n ≥ m, a n = b n) {N : ℕ} (hN : m ≤ N) :
    F.partialSum a s N - F.partialSum b s N = F.partialSum a s m - F.partialSum b s m := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [partialSum_succ,partialSum_succ,h N hN,add_sub_add_right_eq_sub,ih]

/-- Altering finitely many coefficients preserves ordered convergence
at each point, including a conditionally convergent boundary point. -/
theorem ConvergesAt.congr (hs : F.ConvergesAt a s) (he : a =ᶠ[atTop] b) :
    F.ConvergesAt b s := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 he
  refine ⟨_,(hs.tendsto.sub_const (F.partialSum a s m - F.partialSum b s m)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop m] with N hN
  rw [← F.partialSum_sub_const_of_tail_eq s hm hN,sub_sub_cancel]

/-- The ordered abscissa depends only on the tail of the coefficient sequence. -/
theorem abscissa_congr (F : DirichletFrequency) (he : a =ᶠ[atTop] b) :
    F.abscissa a = F.abscissa b := by
  have hi (s : ℂ) : F.ConvergesAt a s ↔ F.ConvergesAt b s :=
    ⟨fun h => h.congr he,fun h => h.congr he.symm⟩
  simp only [abscissa,hi]

/-- The absolute abscissa is likewise insensitive to any finite initial segment. -/
theorem absoluteAbscissa_congr (F : DirichletFrequency) (he : a =ᶠ[atTop] b) :
    F.absoluteAbscissa a = F.absoluteAbscissa b := by
  rw [absoluteAbscissa_eq_abscissa_norm,absoluteAbscissa_eq_abscissa_norm]
  apply F.abscissa_congr
  filter_upwards [he] with n hn
  rw [hn]

/-- Negating all coefficients leaves the ordered abscissa unchanged. -/
theorem abscissa_neg (F : DirichletFrequency) (a : ℕ → ℂ) :
    F.abscissa (-a) = F.abscissa a := by
  have hi (s : ℂ) : F.ConvergesAt (-a) s ↔ F.ConvergesAt a s :=
    ⟨fun h => by simpa using h.neg,fun h => h.neg⟩
  simp only [abscissa,hi]

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
