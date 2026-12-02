import AnalyticNumberTheory.DirichletLFunctions.CharacterLogExpansion

/-! # The two-sided Euler-normalized argument term in character zero counting -/

noncomputable section

open Complex Real Finset

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The signed difference of the normalized arguments on the critical line, divided
by π. A nonreal character need not have opposite arguments at the two heights. -/
def characterArgumentS (hp : χ.IsPrimitive) (hq : 2≤q) (T : ℝ) : ℝ :=
  ((characterWindowLog hp hq T ((1/2:ℂ)+(T:ℂ)*I)).im-
    (characterWindowLog hp hq (-T) ((1/2:ℂ)+((-T:ℝ):ℂ)*I)).im)/Real.pi

/-- The Euler-normalized argument is O(log(q(|t|+2))) on the entire closed strip
−3/2 ≤ Re(s) ≤ 5/2 at each regular point, including the principal values on the cuts. -/
theorem abs_im_characterWindowLog_le :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], ∀ (hq : 2≤q) {χ : DirichletCharacter ℂ q}
      (hp : χ.IsPrimitive) (s : ℂ), -(3/2:ℝ)≤s.re → s.re≤5/2 → χ.LFunction s≠0 →
      |(characterWindowLog hp hq s.im s).im| ≤ C*Real.log ((q:ℝ)*(|s.im|+2)) := by
  obtain ⟨A,hA,HA⟩ := characterWindowLog_local_zero_expansion
  obtain ⟨B,hB,HB⟩ := primitive_zero_window_multiplicity
  refine ⟨A+2*Real.pi*B+Real.pi,by positivity,?_⟩
  intro q _ hq χ hp s hl hr hL
  let T := Real.log ((q:ℝ)*(|s.im|+2))
  let S := characterZeroWindow χ s.im 1
  let m (ρ : CriticalStripZerosL χ) := analyticOrderNatAt χ.LFunction (ρ:ℂ)
  let P := characterPrincipalZeroLogs χ s.im s
  let w := characterWindowLog hp hq s.im s
  have hT : 1≤T := (conductor_log_bounds hq (abs_nonneg s.im)).1
  have hA' := (Complex.abs_im_le_norm (w-P)).trans (HA hq hp s hl hr hL).2
  change |w.im-P.im| ≤ A*T at hA'
  have hmass := HB hq hp s.im 1 zero_le_one
  norm_num only [one_pow,one_add_one_eq_two] at hmass
  change (∑ ρ ∈ S, (m ρ:ℝ)) ≤ 2*B*T at hmass
  have hPim : P.im=(s+(parityExp χ:ℂ)).arg+
      ∑ ρ ∈ S, (m ρ:ℝ)*(s-(ρ:ℂ)).arg := by
    simp [P,characterPrincipalZeroLogs,S,m,Complex.im_sum,Complex.mul_im,Complex.log_im]
  have hSum : |∑ ρ ∈ S,(m ρ:ℝ)*(s-(ρ:ℂ)).arg| ≤ Real.pi*(2*B*T) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc ∑ ρ ∈ S, |(m ρ:ℝ)*(s-(ρ:ℂ)).arg| ≤ ∑ ρ ∈ S, Real.pi*(m ρ:ℝ) := by
           apply sum_le_sum
           intro ρ _
           rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
           exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (Nat.cast_nonneg _)
         _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hmass Real.pi_pos.le
  have hP := abs_add_le (s+(parityExp χ:ℂ)).arg (∑ ρ ∈ S, (m ρ:ℝ)*(s-(ρ:ℂ)).arg)
  rw [←hPim] at hP
  have hh := abs_add_le (w.im-P.im) P.im
  rw [sub_add_cancel] at hh
  change |w.im| ≤ (A+2*Real.pi*B+Real.pi)*T
  nlinarith only [hA',hSum,hP,hh,Complex.abs_arg_le_pi (s+(parityExp χ:ℂ)),
    mul_le_mul_of_nonneg_left hT Real.pi_pos.le]

/-- The critical-line argument difference costs one conductor-height logarithm whenever
both endpoints are regular; no symmetry about the real axis is assumed. -/
theorem abs_characterArgumentS_le :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], ∀ (hq : 2≤q) {χ : DirichletCharacter ℂ q}
      (hp : χ.IsPrimitive) (T : ℝ), χ.LFunction ((1/2:ℂ)+(T:ℂ)*I)≠0 →
      χ.LFunction ((1/2:ℂ)+((-T:ℝ):ℂ)*I)≠0 → |characterArgumentS hp hq T| ≤ C*Real.log ((q:ℝ)*(|T|+2)) := by
  obtain ⟨A,hA,HA⟩ := abs_im_characterWindowLog_le
  refine ⟨2*A/Real.pi,by positivity,?_⟩
  intro q _ hq χ hp T hpos hneg
  have hh (t : ℝ) (h : χ.LFunction ((1/2:ℂ)+(t:ℂ)*I)≠0) :
      |(characterWindowLog hp hq t ((1/2:ℂ)+(t:ℂ)*I)).im| ≤ A*Real.log ((q:ℝ)*(|t|+2)) := by
    have hs := HA hq hp _ (by norm_num : -(3/2:ℝ)≤((1/2:ℂ)+(t:ℂ)*I).re) (by norm_num) h
    simpa using hs
  have h₁ := hh T hpos
  have h₂ := hh (-T) hneg
  rw [abs_neg] at h₂
  rw [characterArgumentS,abs_div,abs_of_pos Real.pi_pos]
  calc _ ≤ (A*Real.log ((q:ℝ)*(|T|+2))+A*Real.log ((q:ℝ)*(|T|+2)))/Real.pi :=
         div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂)) Real.pi_pos.le
       _ = _ := by ring

end AnalyticNumberTheory.DirichletLFunctions
