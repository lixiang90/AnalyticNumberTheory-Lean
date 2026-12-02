import AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization

/-! # Choosing an ordinate separated from a finite set -/

open Finset
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.AnalyticTools

/-- An interval contains a point at distance at least half its length divided by
one plus the number of excluded ordinates from each of those ordinates. -/
theorem exists_mem_Icc_separated_from_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ) {a b : ℝ} (hab : a<b) :
    ∃ t ∈ Set.Icc a b, ∀ z∈S, (b-a)/(2*((S.card:ℝ)+1))≤|t-f z| := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let g (n : ℕ) : ℝ := if h : n<S.card then f (e.symm ⟨n,h⟩)-a+(b-a) else 0
  obtain ⟨r,hr,H⟩ := exists_radius_mem_Icc_avoiding (range S.card) g (sub_pos.mpr hab)
  refine ⟨r+a-(b-a),⟨by linarith [hr.1],by linarith [hr.2]⟩,?_⟩
  intro z hz
  let j := e ⟨z,hz⟩
  have h := H j.val (mem_range.mpr j.isLt)
  have hj : g j.val=f z-a+(b-a) := by simp [g,j.isLt,j]
  rw [card_range,hj] at h
  simpa only [show r+a-(b-a)-f z=r-(f z-a+(b-a)) by ring] using h

end AnalyticNumberTheory.AnalyticTools
