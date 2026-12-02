import AnalyticNumberTheory.DirichletLFunctions.GlobalCharacterZeroPoles
import AnalyticNumberTheory.DirichletLFunctions.HadamardConstants

/-! # Isolating the poles nearest to one in a primitive zero window -/

noncomputable section

open Complex Real Finset
open scoped ComplexConjugate
namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The critical-strip zeros of ordinate at most one in absolute value
and distance at most δ from one, counted here as distinct points. -/
def nearOneZeroWindow (χ : DirichletCharacter ℂ q) (δ : ℝ) : Finset (CriticalStripZerosL χ) :=
  (characterZeroWindow χ 0 1).filter fun ρ => ‖1-(ρ:ℂ)‖≤δ

/-- At one, each omitted pole costs at most its multiplicity divided by δ.
The resulting estimate holds for every positive radius. -/
theorem characterXi_near_one_pole_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ {δ : ℝ}, 0<δ →
        ‖logDeriv (characterXi χ) 1-∑ ρ∈nearOneZeroWindow χ δ,
          (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(1-(ρ:ℂ))⁻¹‖ ≤
        C*(1+δ⁻¹)*Real.log (2*(q:ℝ)) := by
  classical
  obtain ⟨A,hA,HA⟩ := exists_characterXi_local_zero_bound
  obtain ⟨B,hB,HB⟩ := primitive_zero_window_multiplicity
  refine ⟨2*A+2*B,by positivity,?_⟩
  intro q _ hq χ hp δ hδ
  let S := characterZeroWindow χ 0 1
  let U := S.filter (fun ρ : CriticalStripZerosL χ => ¬‖1-(ρ:ℂ)‖≤δ)
  let m (ρ : CriticalStripZerosL χ) : ℝ := analyticOrderNatAt χ.LFunction (ρ:ℂ)
  let P (ρ : CriticalStripZerosL χ) : ℂ := (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(1-(ρ:ℂ))⁻¹
  let L := Real.log (2*(q:ℝ))
  have hq' : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hL : 0≤L := Real.log_nonneg (by linarith : (1:ℝ)≤2*q)
  have hm := HB hq hp 0 1 (by norm_num)
  change (∑ ρ∈S,m ρ) ≤ _ at hm
  norm_num [L,mul_comm (q:ℝ)] at hm
  have hu : ‖∑ ρ∈U,P ρ‖ ≤ (2*B*L)*δ⁻¹ := by
    calc
      _ ≤ ∑ ρ∈U,‖P ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ∈U,m ρ*δ⁻¹ := by
        apply sum_le_sum
        intro ρ hρ
        have hρ' := lt_of_not_ge (mem_filter.mp hρ).2
        dsimp only [P,m]
        rw [norm_mul,Complex.norm_natCast,norm_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ hρ'.le) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [←sum_mul]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hδ.le)
        exact (sum_le_sum_of_subset_of_nonneg (show U⊆S from filter_subset ..)
          (fun ρ _ _ => Nat.cast_nonneg _)).trans hm
  have hn := isPrimitive_ne_one hp hq
  have hX : characterXi χ 1 ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
    (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hn) (by simp))
  have hlocal := HA hq hp 1 hX
  norm_num [mul_comm (q:ℝ)] at hlocal
  have hs : (∑ ρ∈nearOneZeroWindow χ δ,P ρ)+(∑ ρ∈U,P ρ)=∑ ρ∈S,P ρ :=
    sum_filter_add_sum_filter_not S _ P
  have ht := norm_add_le (logDeriv (characterXi χ) 1-∑ ρ∈S,P ρ) (∑ ρ∈U,P ρ)
  rw [show logDeriv (characterXi χ) 1-(∑ ρ∈S,P ρ)+(∑ ρ∈U,P ρ)=
    logDeriv (characterXi χ) 1-∑ ρ∈nearOneZeroWindow χ δ,P ρ by rw [←hs]; abel] at ht
  change ‖logDeriv (characterXi χ) 1-∑ ρ∈nearOneZeroWindow χ δ,P ρ‖ ≤ (2*A+2*B)*(1+δ⁻¹)*L
  have ha : ‖logDeriv (characterXi χ) 1-∑ ρ∈S,P ρ‖≤A*2*L := hlocal
  exact ht.trans ((add_le_add ha hu).trans (by nlinarith only [mul_nonneg (mul_nonneg hA.le hL) (inv_nonneg.mpr hδ.le),mul_nonneg hB.le hL]))

/-- Reflection identifies the linear Hadamard constant with the negative
conjugate of the logarithmic derivative at one, including the near-pole term. -/
theorem hadamard_constant_near_one_pole_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ {δ : ℝ}, 0<δ →
        ‖logDeriv (characterXi χ) 0+conj (∑ ρ∈nearOneZeroWindow χ δ,
          (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(1-(ρ:ℂ))⁻¹)‖ ≤
        C*(1+δ⁻¹)*Real.log (2*(q:ℝ)) := by
  obtain ⟨C,hC,HC⟩ := characterXi_near_one_pole_bound
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hp δ hδ
  have h := HC hq hp hδ
  let B := logDeriv (characterXi χ) 0
  let Z := ∑ ρ∈nearOneZeroWindow χ δ,(analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(1-(ρ:ℂ))⁻¹
  rw [logDeriv_characterXi_one hp hq] at h
  change ‖B+conj Z‖ ≤ _
  calc
    _ = ‖conj (B+conj Z)‖ := (Complex.norm_conj _).symm
    _ = ‖-(conj B+Z)‖ := by rw [norm_neg,map_add,Complex.conj_conj]
    _ = ‖-conj B-Z‖ := by congr 1; abel
    _ ≤ _ := h

end AnalyticNumberTheory.DirichletLFunctions
