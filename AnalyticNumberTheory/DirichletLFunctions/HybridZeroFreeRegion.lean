import AnalyticNumberTheory.DirichletLFunctions.VinogradovKorobovZeroFree

/-! # A hybrid zero-free region for all characters at every height -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

private theorem one_lt_log_ten : 1 < Real.log 10 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])

/-- The hybrid denominator is positive at height ten and above. -/
theorem dirichletVinogradovDenom_pos (q : ℕ) [NeZero q] {T : ℝ} (hT : 10≤T) :
    0 < dirichletVinogradovDenom q T := by
  have h := one_lt_log_ten.trans_le (Real.log_le_log (by norm_num) hT)
  exact add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans h) _)
    (Real.rpow_pos_of_pos (Real.log_pos h) _)) (Real.log_nonneg (by exact_mod_cast NeZero.pos q))

/-- The height denominator is nondecreasing from ten onwards. -/
theorem vinogradovKorobovDenom_mono_on_ten : MonotoneOn vinogradovKorobovDenom (Ici 10) := by
  intro x hx y _ hxy
  have hx' := one_lt_log_ten.trans_le (Real.log_le_log (by norm_num) hx)
  have h₁ := Real.log_le_log (show 0<x from (by norm_num : (0:ℝ)<10).trans_le hx) hxy
  have h₂ := Real.log_le_log (zero_lt_one.trans hx') h₁
  exact mul_le_mul (Real.rpow_le_rpow (zero_lt_one.trans hx').le h₁ (by norm_num))
    (Real.rpow_le_rpow (Real.log_pos hx').le h₂ (by norm_num))
    (Real.rpow_nonneg (Real.log_pos hx').le _) (Real.rpow_nonneg ((zero_lt_one.trans hx').le.trans h₁) _)

/-- Uniform Vinogradov–Korobov zero-free region for all Dirichlet characters.
The only possible exception is a simple real zero of a nonprincipal real
character, unique for that character in the resulting real interval. -/
theorem dirichlet_vinogradovKorobov_zero_free_region :
    ∃ c : ℝ, 0<c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ≠1 ∨ s≠1) → 1-c/dirichletVinogradovDenom q (|s.im|+10) ≤ s.re → χ.LFunction s=0 →
      IsReal χ ∧ χ≠1 ∧ s.im=0 ∧ s.re<1 ∧ analyticOrderNatAt χ.LFunction s=1 ∧
        ∀ β : ℝ, 1-c/dirichletVinogradovDenom q 10 ≤ β → χ.LFunction (β:ℂ)=0 → β=s.re := by
  obtain ⟨d,hd,T,hT,high⟩ := dirichlet_vinogradovKorobov_high_zero_free
  obtain ⟨a,ha,low⟩ := zeroFreeRegion
  let D₀ := vinogradovKorobovDenom 10
  have hd₀ : 0<D₀ := by simpa [D₀,dirichletVinogradovDenom] using dirichletVinogradovDenom_pos 1 (T:=10) le_rfl
  let K := max 1 (Real.log (T+2)/D₀)
  have hK₁ : 1≤K := le_max_left ..
  have hK : 0<K := zero_lt_one.trans_le hK₁
  have hLK : Real.log (T+2) ≤ K*D₀ := (div_le_iff₀ hd₀).mp (le_max_right ..)
  let c := min d (a/K)
  have hc : 0<c := lt_min hd (div_pos ha hK)
  have hcK : c*K ≤ a := (le_div_iff₀ hK).mp (min_le_right ..)
  have hlow {q : ℕ} [NeZero q] {t : ℝ} (ht : 0≤t) (ht' : t≤T) :
      c/dirichletVinogradovDenom q (t+10) ≤ a/Real.log ((q:ℝ)*(t+2)) := by
    have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.pos q
    have hp := dirichletVinogradovDenom_pos q (show 10≤t+10 by linarith)
    have hL : 0<Real.log ((q:ℝ)*(t+2)) := Real.log_pos (by nlinarith only [hq,ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) ht])
    have hbound : Real.log ((q:ℝ)*(t+2)) ≤ K*dirichletVinogradovDenom q (t+10) := by
      rw [Real.log_mul (by positivity) (by positivity),dirichletVinogradovDenom,mul_add]
      have hf : D₀≤vinogradovKorobovDenom (t+10) := vinogradovKorobovDenom_mono_on_ten
        (show (10:ℝ)≤10 from le_rfl) (show 10≤t+10 by linarith) (by linarith)
      have hq' := le_mul_of_one_le_left (Real.log_nonneg hq) hK₁
      have hlog := Real.log_le_log (by positivity : 0<t+2) (show t+2≤T+2 by linarith)
      linarith only [hLK,hq',hlog,mul_le_mul_of_nonneg_left hf hK.le]
    apply (div_le_div_iff₀ hp hL).mpr
    calc
      _ ≤ c*(K*dirichletVinogradovDenom q (t+10)) := mul_le_mul_of_nonneg_left hbound hc.le
      _ = (c*K)*dirichletVinogradovDenom q (t+10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcK hp.le
  refine ⟨c,hc,?_⟩
  intro q _ χ s hs hstrip hz
  by_cases ht : T≤|s.im|
  · have hgt := hT.trans ht
    have hmon : dirichletVinogradovDenom q |s.im| ≤ dirichletVinogradovDenom q (|s.im|+10) :=
      add_le_add (vinogradovKorobovDenom_mono_on_ten hgt (by change 10≤|s.im|+10; linarith) (by linarith)) le_rfl
    have hw := div_le_div₀ hd.le (min_le_left d (a/K)) (dirichletVinogradovDenom_pos q hgt) hmon
    exact False.elim (high χ s ht (by linarith only [hstrip,hw]) hz)
  · have hw := hlow (q:=q) (abs_nonneg s.im) (le_of_not_ge ht)
    obtain ⟨hr,hn,hi,hs',hm,HU⟩ := low χ s hs (by linarith only [hstrip,hw]) hz
    refine ⟨hr,hn,hi,hs',hm,fun β hβ hb => HU β ?_ hb⟩
    have h0 := hlow (q:=q) (t:=0) le_rfl (by linarith)
    rw [zero_add,zero_add,mul_comm (q:ℝ)] at h0
    linarith only [hβ,h0]

end AnalyticNumberTheory.DirichletLFunctions
