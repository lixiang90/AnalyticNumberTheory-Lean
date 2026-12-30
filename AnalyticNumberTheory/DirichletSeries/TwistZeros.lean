import AnalyticNumberTheory.DirichletSeries.ReciprocalEulerProducts
import AnalyticNumberTheory.DirichletSeries.PrimeAbscissa

/-! # Zeros in the absolute convergence half-plane of a Möbius twist -/

noncomputable section
open Complex Nat
namespace AnalyticNumberTheory.DirichletSeries

variable {f : ℕ → ℂ}

/-- A Möbius twist of completely multiplicative coefficients has a zero
in its own open absolute half-plane precisely when it lowers the abscissa. -/
theorem IsCompletelyMultiplicative.strict_drop_iff_exists_zero
    (hf : IsCompletelyMultiplicative f) :
    LSeries.abscissaOfAbsConv (moebiusTwist f) < LSeries.abscissaOfAbsConv f ↔
      ∃ s : ℂ, LSeries.abscissaOfAbsConv (moebiusTwist f) < s.re ∧
        LSeries (moebiusTwist f) s = 0 := by
  constructor
  · intro h
    rw [hf.abscissaOfAbsConv_eq_max,lt_max_iff] at h
    have hb := h.resolve_left (lt_irrefl _)
    obtain ⟨p,hp⟩ := lt_iSup_iff.mp hb
    let s : ℂ := Complex.log (f p) / (Real.log (p:ℝ) : ℂ)
    have hz : localEulerFactor p (f p) s = 0 := by
      rw [localEulerFactor_eq_zero_iff_lattice p.prop.1.one_lt p.prop.2]
      exact ⟨0,by simp [s]⟩
    have hs : LSeries.abscissaOfAbsConv (moebiusTwist f) < s.re := by
      rw [localEulerFactor_zero_re p.prop.1.one_lt hz]
      exact hp
    refine ⟨s,hs,(hf.moebiusTwist_eq_zero_iff
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re hs)).mpr ?_⟩
    exact ⟨⟨p,p.prop.1⟩,(localEulerFactor_eq_zero_iff p.prop.1.pos _ s).mp hz⟩
  · rintro ⟨s,hs,hz⟩
    refine hs.trans_le (le_of_not_gt fun h => ?_)
    have hprod := hf.LSeries_mul_moebiusTwist (LSeriesSummable_of_abscissaOfAbsConv_lt_re h)
    simp [hz] at hprod

/-- Equivalent zero-free formulation of preservation of the absolute abscissa. -/
theorem IsCompletelyMultiplicative.abscissa_eq_iff_zero_free_twist
    (hf : IsCompletelyMultiplicative f) :
    LSeries.abscissaOfAbsConv (moebiusTwist f) = LSeries.abscissaOfAbsConv f ↔
      ∀ s : ℂ, LSeries.abscissaOfAbsConv (moebiusTwist f) < s.re →
        LSeries (moebiusTwist f) s ≠ 0 := by
  have he := not_congr hf.strict_drop_iff_exists_zero
  rw [not_lt] at he
  simp only [not_exists,not_and] at he
  exact ⟨fun e => he.mp e.ge,fun h => le_antisymm (abscissaOfAbsConv_moebiusTwist_le f) (he.mpr h)⟩

end AnalyticNumberTheory.DirichletSeries
