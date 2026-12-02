import AnalyticNumberTheory.DirichletLFunctions.RealCharacterZeroHeight
import AnalyticNumberTheory.DirichletLFunctions.PrincipalZeroFreeWidths

/-! # A uniform explicit logarithmic zero-free region -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Uniform explicit zero-free region for all Dirichlet characters, primitive
or induced. At large q(|t|+2) a zero in the closed strip of width
(67/1000)/log(q(|t|+2)) can only be a simple real zero of a nonprincipal real
character. The pole of the principal character is excluded. -/
theorem dirichlet_explicit_zero_free_region :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      s ≠ 1 → Y₀ ≤ (q:ℝ)*(|s.im|+2) → 1-(67/1000)/Real.log ((q:ℝ)*(|s.im|+2)) ≤ s.re →
      χ.LFunction s = 0 → IsReal χ ∧ χ ≠ 1 ∧ s.im = 0 ∧ analyticOrderNatAt χ.LFunction s = 1 := by
  obtain ⟨U,hU,HC⟩ := complex_character_explicit_zero_free
  obtain ⟨V,_,HR⟩ := real_character_near_one_zero_height
  obtain ⟨W,_,HP⟩ := principal_character_arbitrary_logarithmic_width (by norm_num : (0:ℝ)<67/1000)
  obtain ⟨Q,hQ,HQ⟩ := fixed_level_low_rectangle_unique
  let Y₀ := max U (max V (max W (3*(Q:ℝ))))
  refine ⟨Y₀,hU.trans (le_max_left ..),?_⟩
  intro q _ χ s hn hY hβ hz
  have hu := (le_max_left ..).trans hY
  have hrest := (le_max_right ..).trans hY
  have hv := (le_max_left ..).trans hrest
  have hrest' := (le_max_right ..).trans hrest
  have hw := (le_max_left ..).trans hrest'
  have hQY := (le_max_right ..).trans hrest'
  have hreal : IsReal χ := by
    by_contra he
    have hcomp : IsComplexChar χ := fun h => he ((isReal_iff_sq_eq_one χ).mpr h)
    exact HC hcomp s hu hβ hz
  have hnp : χ ≠ 1 := by rintro rfl; exact HP q s hn hw hβ hz
  let t := |s.im|
  let L := Real.log ((q:ℝ)*(t+2))
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL₁ : 1 ≤ L := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [hU.trans hu,Real.exp_one_lt_d9])
  have hL : 0 < L := by linarith
  have hβ₁ : s.re < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hnp) h hz
  have hstrip : s ∈ CriticalStripZerosL χ := by
    have hsmall : (67/1000)/L < 1 := (div_lt_iff₀ hL).mpr (by linarith)
    change 1-(67/1000)/L ≤ s.re at hβ
    exact ⟨by linarith,hβ₁,hz⟩
  have ht := HR hreal hnp hstrip hv hβ
  change t*L < 3/5 at ht
  have ht₀ : 0 ≤ t := abs_nonneg _
  have ht₁ : t < 1 := by linarith only [ht,mul_le_mul_of_nonneg_left hL₁ ht₀]
  have hlevel : Q ≤ q := by
    change 3*(Q:ℝ) ≤ (q:ℝ)*(t+2) at hQY
    exact_mod_cast (show (Q:ℝ) ≤ q by nlinarith only [hQY,mul_le_mul_of_nonneg_left ht₁.le (Nat.cast_nonneg (α:=ℝ) q)])
  have hq₃ : (3:ℝ) ≤ q := by exact_mod_cast hQ.trans hlevel
  have hql : 0 < Real.log (q:ℝ) := Real.log_pos (by linarith)
  have hlogs : Real.log (q:ℝ) ≤ L := Real.log_le_log (by positivity)
    (by dsimp only [t]; nlinarith only [hq,Nat.cast_nonneg (α:=ℝ) q,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg s.im)])
  have hwidth : (67/1000)/L ≤ (23/250)/Real.log q := div_le_div₀ (by norm_num) (by norm_num) hql hlogs
  have hb : 1-(23/250)/Real.log q ≤ s.re := by
    change 1-(67/1000)/L ≤ s.re at hβ
    linarith only [hβ,hwidth]
  have ht' : |s.im| ≤ (3/5)/Real.log q := (le_div_iff₀ hql).mpr
    ((mul_le_mul_of_nonneg_left hlogs ht₀).trans ht.le)
  obtain ⟨_,_,him,_,hm⟩ := HQ hlevel hreal hreal hstrip hstrip hb ht' hb ht'
  exact ⟨hreal,hnp,him,hm⟩

/-- At a sufficiently large fixed modulus any two characters with zeros in
the explicit strip have the same exceptional character and the same simple
real zero. There is no restriction on either initial ordinate. -/
theorem fixed_level_explicit_strip_unique :
    ∃ Q : ℕ, 3 ≤ Q ∧ ∀ {q : ℕ} [NeZero q], Q ≤ q → ∀ (χ ψ : DirichletCharacter ℂ q) (s w : ℂ),
      s ≠ 1 → w ≠ 1 → 1-(67/1000)/Real.log ((q:ℝ)*(|s.im|+2)) ≤ s.re →
      1-(67/1000)/Real.log ((q:ℝ)*(|w.im|+2)) ≤ w.re → χ.LFunction s=0 → ψ.LFunction w=0 →
      χ=ψ ∧ s=w ∧ IsReal χ ∧ χ≠1 ∧ s.im=0 ∧ analyticOrderNatAt χ.LFunction s=1 := by
  obtain ⟨Y₀,_,H⟩ := dirichlet_explicit_zero_free_region
  obtain ⟨Q,hQ,J⟩ := fixed_level_explicit_exceptional_real_zero
  obtain ⟨N,hN⟩ := exists_nat_ge Y₀
  refine ⟨max Q N,hQ.trans (le_max_left ..),?_⟩
  intro q _ hq χ ψ s w hs hw hb hg hz hν
  have hlevel := (le_max_left ..).trans hq
  have hq₃ : (3:ℝ) ≤ q := by exact_mod_cast hQ.trans hlevel
  have hlarge (z : ℂ) : Y₀ ≤ (q:ℝ)*(|z.im|+2) := by
    have hN' : (N:ℝ) ≤ q := by exact_mod_cast (le_max_right Q N).trans hq
    nlinarith only [hN,hN',hq₃,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg z.im)]
  obtain ⟨hr,hn,hi,hm⟩ := H χ s hs (hlarge s) hb hz
  obtain ⟨hr',hn',hi',_⟩ := H ψ w hw (hlarge w) hg hν
  have hs' : (s.re:ℂ)=s := Complex.ext rfl (by simp [hi])
  have hw' : (w.re:ℂ)=w := Complex.ext rfl (by simp [hi'])
  have hlt : s.re < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hn) h hz
  have hlt' : w.re < 1 := lt_of_not_ge fun h => ψ.LFunction_ne_zero_of_one_le_re (.inl hn') h hν
  simp only [hi,hi',abs_zero,zero_add] at hb hg
  have hl : 0 < Real.log (q:ℝ) := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<q) (show (q:ℝ)≤q*2 by linarith)
  have hwidth : (67/1000)/Real.log ((q:ℝ)*2) ≤ (23/250)/Real.log q := div_le_div₀ (by norm_num) (by norm_num) hl hlog
  obtain ⟨he,hv,_,_⟩ := J hlevel hr hr' (by linarith only [hb,hwidth]) hlt (by linarith only [hg,hwidth]) hlt'
    (by simpa only [hs'] using hz) (by simpa only [hw'] using hν)
  exact ⟨he,Complex.ext hv (hi.trans hi'.symm),hr,hn,hi,hm⟩

end AnalyticNumberTheory.DirichletLFunctions
