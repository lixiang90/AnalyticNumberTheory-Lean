import AnalyticNumberTheory.DirichletLFunctions.HybridVinogradovDisks
import AnalyticNumberTheory.DirichletLFunctions.DiskZeroCriterion

/-! # The hybrid Vinogradov–Korobov zero-free region at high ordinates -/

noncomputable section

open Complex Real Filter
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

/-- At all sufficiently large heights, uniformly in every character and modulus,
there are no zeros in the closed strip of width d/(log q + (log |t|)²ᐟ³
(log log |t|)¹ᐟ³). The starting height is absolute. -/
theorem dirichlet_vinogradovKorobov_high_zero_free :
    ∃ d : ℝ, 0<d ∧ ∃ T₀ : ℝ, 10≤T₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), T₀≤|s.im| → 1-d/dirichletVinogradovDenom q |s.im|≤s.re → χ.LFunction s≠0 := by
  obtain ⟨A,hA,HD⟩ := LFunction_vinogradov_hybrid_disks
  obtain ⟨C,hC,HP⟩ := neg_logDeriv_riemannZeta_real_le
  let b := 1/(200*A)
  have hAp : 0<A := by linarith
  have hb : 0<b := by dsimp [b]; positivity
  have hAb : 20*A*b=1/10 := by dsimp [b]; field_simp <;> ring
  obtain ⟨V,hV⟩ := eventually_atTop.mp ((HD b hb).and
    (tendsto_vinogradovKorobovDenom.eventually_ge_atTop (30*C*b)))
  refine ⟨b/10,by positivity,max 10 V,le_max_left ..,?_⟩
  intro q _ χ s hs hstrip
  let T := |s.im|
  let r := (Real.log (Real.log T)/Real.log T)^(2/3:ℝ)
  let D := dirichletVinogradovDenom q T
  let h := b/D
  have hT : 10≤T := (le_max_left ..).trans hs
  obtain ⟨⟨hr,H⟩,hDC⟩ := hV T ((le_max_right ..).trans hs)
  obtain ⟨hd,hh,hh',hw,HH⟩ := H q
  have h₁ := HH χ s.im (le_rfl : T ≤ T) (by change T≤2*T; linarith)
  have ht₂ : |2*s.im|=2*T := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂ := HH (χ^2) (2*s.im) (by rw [ht₂]; linarith) ht₂.le
  have ht : s.im ≠ 0 := by intro he; change 10≤|s.im| at hT; rw [he,abs_zero] at hT; linarith
  have hp := HP (1+h) ⟨by linarith,by linarith⟩
  rw [add_sub_cancel_left] at hp
  have hlow : vinogradovKorobovDenom T ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast NeZero.pos q))
  have hC' : 3*C*h ≤ 1/10 := by
    dsimp only [h]
    rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith only [hDC,hlow]
  have hM : (20/r*Real.log (Real.exp (A*r*D)))*h ≤ 1/10 := by
    dsimp only [h]
    rw [Real.log_exp]
    calc
      _ = 20*A*b := by field_simp [show r≠0 from hr.ne',show D≠0 from hd.ne'] <;> ring
      _ ≤ _ := hAb.le
  have hz := LFunction_zero_free_of_disk_bounds χ (β:=s.re) ht hh hr hw h₁ h₂ hp hC' hM
    (by change 1-(b/10)/D≤s.re at hstrip; change 1-(b/D)/10≤s.re; convert hstrip using 1 <;> ring)
  simpa only [Complex.re_add_im] using hz

end AnalyticNumberTheory.DirichletLFunctions
