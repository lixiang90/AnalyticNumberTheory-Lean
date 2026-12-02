import AnalyticNumberTheory.AnalyticTools.Gamma.DigammaPositiveStrip
import AnalyticNumberTheory.DirichletLFunctions.CompletionLogDerivative

/-! # The leading conductor-height term in the real logarithmic derivative -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The ordinary logarithmic derivative is uniformly bounded, independently
of modulus and character, in each closed half-plane strictly to the right of one. -/
theorem norm_logDeriv_LFunction_closed_halfPlane (a : ℝ) (ha : 1<a) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
      a≤s.re → ‖logDeriv χ.LFunction s‖≤C := by
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_LFunction_re_gt_one_le
  obtain ⟨B,hB,HB⟩ := norm_logDeriv_LFunction_re_ge_two
  refine ⟨1/(a-1)+A+B,by positivity [sub_pos.mpr ha],fun {q} _ χ {s} hs => ?_⟩
  by_cases h₂ : 2≤s.re
  · linarith [HB χ s h₂,one_div_pos.mpr (sub_pos.mpr ha)]
  · have h := HA χ s (ha.trans_le hs) (le_of_lt (lt_of_not_ge h₂))
    have he := one_div_le_one_div_of_le (sub_pos.mpr ha) (sub_le_sub_right hs 1)
    linarith

/-- On 1≤Re(s)≤B the conductor and gamma factors together contribute one half
of log(q(|Im s|+2)) to the real logarithmic derivative, up to a bounded amount.
The remainder depends only on the fixed right endpoint B. -/
theorem abs_re_completion_sub_half_log_height (B : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ≠1 → 2≤q → ∀ {s : ℂ}, 1≤s.re → s.re≤B →
      |(logDeriv (characterXi χ) s).re-(logDeriv χ.LFunction s).re-
        Real.log ((q:ℝ)*(|s.im|+2))/2|≤C := by
  obtain ⟨A,hA,H⟩ := abs_re_digamma_sub_log_one_add_height (1/2) ((B+1)/2) (by norm_num)
  have hπ : 0<Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(A+Real.log Real.pi+Real.log 2)/2,by positivity,?_⟩
  intro q _ χ hn hq s hl hu
  let z := (s+(parityExp χ:ℂ))/2
  have hr : z.re=(s.re+(parityExp χ:ℝ))/2 := by simp [z]
  have hi : z.im=s.im/2 := by simp [z]
  have he := congrArg Complex.re (logDeriv_characterXi_sub_LFunction hn hq (χ.LFunction_ne_zero_of_one_le_re (.inl hn) hl))
  have hf : (logDeriv (characterXi χ) s).re-(logDeriv χ.LFunction s).re =
      (Real.log (q:ℝ)-Real.log Real.pi+(AnalyticTools.Gamma.digamma z).re)/2 := by simpa only [z,sub_re,add_re,ofReal_re,Complex.div_ofNat_re] using he
  have hz : z.re∈Icc (1/2:ℝ) ((B+1)/2) := by
    rw [hr]; constructor
    · linarith [Nat.cast_nonneg (α:=ℝ) (parityExp χ)]
    · have hk : (parityExp χ:ℝ)≤1 := by exact_mod_cast parityExp_le_one χ
      linarith
  have h := H z hz
  have hlogs : Real.log (|s.im|+2)=Real.log (|z.im|+1)+Real.log 2 := by
    rw [←Real.log_mul (by positivity) (by norm_num),hi,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [hf,Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne q)) (by positivity),hlogs]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

end AnalyticNumberTheory.DirichletLFunctions
