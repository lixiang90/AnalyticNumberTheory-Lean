import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassFactorization

/-! # Logarithmic differentiation of general Weierstrass products -/

noncomputable section
open Complex Filter Set
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {ι : Type*} {a : ι → ℂ} {p : ι → ℕ} {z : ℂ}

/-- Away from the prescribed points the corrected partial fractions
sum absolutely to the logarithmic derivative of the product. The
correction polynomial can vary with the index. -/
theorem WeierstrassData.hasSum_logDeriv (H : WeierstrassData a p) (hz : ∀ i, z ≠ a i) :
    HasSum (fun i => 1 / (z - a i) +
      ∑ k ∈ Finset.Icc 1 (p i), z ^ (k-1) / a i ^ k)
      (logDeriv (weierstrassProduct a p) z) := by
  let u (i : ι) (w : ℂ) := weierstrassPrimaryFactor (p i) (w / a i) - 1
  have hd (i : ι) : DifferentiableOn ℂ (u i) univ :=
    (((differentiable_weierstrassPrimaryFactor (p i)).comp
      (differentiable_id.div_const (a i))).sub_const 1).differentiableOn
  have hb : ∀ K ⊆ (univ : Set ℂ), IsCompact K → ∃ b : ι → ℝ, Summable b ∧
      ∀ᶠ i in cofinite, ∀ w ∈ K, ‖u i w‖ ≤ b i := fun _ _ hK => H.compact_bound hK
  have hn : ∀ i, 1 + u i z ≠ 0 := by
    intro i
    unfold u
    rw [add_sub_cancel, ne_eq, weierstrassPrimaryFactor_eq_zero_iff,
      div_eq_one_iff_eq (H.ne_zero i)]
    exact hz i
  have hs := Gamma.summable_logDeriv_one_add_of_compact_bound isOpen_univ hd hb (mem_univ z)
  have he := Gamma.logDeriv_tprod_one_add_eq_tsum isOpen_univ hd hb (mem_univ z) hn
  simp only [u, add_sub_cancel] at hs he
  unfold weierstrassProduct
  rw [he]
  exact hs.hasSum.congr_fun fun i =>
    (logDeriv_weierstrassPrimaryFactor_div (p i) (H.ne_zero i) (hz i)).symm

/-- The logarithmic derivative of an entire function consists of the pole
from the zero at the origin, the derivative of the entire logarithm, and
the corrected partial fractions of the remaining zeros. -/
theorem logDeriv_of_weierstrass_factorization {f g : ℂ → ℂ} {m : ℕ}
    (H : WeierstrassData a p) (hg : Differentiable ℂ g)
    (he : ∀ w, f w = w ^ m * exp (g w) * weierstrassProduct a p w)
    (h₀ : z ≠ 0) (hz : ∀ i, z ≠ a i) :
    logDeriv f z = (m:ℂ) / z + deriv g z +
      ∑' i, (1 / (z - a i) + ∑ k ∈ Finset.Icc 1 (p i), z ^ (k-1) / a i ^ k) := by
  have hp : weierstrassProduct a p z ≠ 0 := by
    rw [ne_eq, H.eq_zero_iff]
    exact not_exists.mpr hz
  have hd : DifferentiableAt ℂ (fun w : ℂ => w ^ m) z := (differentiable_id.pow m) z
  have hE : DifferentiableAt ℂ (fun w => exp (g w)) z := hg.cexp z
  have hl : logDeriv (fun w => exp (g w)) z = deriv g z := by
    rw [logDeriv_apply, (hg z).hasDerivAt.cexp.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  rw [funext he, logDeriv_fun_mul (f := fun w : ℂ => w^m * exp (g w))
    (g := weierstrassProduct a p) z (mul_ne_zero (pow_ne_zero m h₀) (exp_ne_zero (g z)))
    hp (hd.fun_mul hE) (H.differentiable z),
    logDeriv_fun_mul (f := fun w : ℂ => w^m) (g := fun w => exp (g w)) z (pow_ne_zero m h₀) (exp_ne_zero (g z)) hd hE,
    logDeriv_pow, hl, (H.hasSum_logDeriv hz).tsum_eq]

/-- Partial fractions for the logarithmic derivative of an arbitrary
nonzero entire function, with an entire remainder and variable corrections. -/
theorem weierstrass_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    ∃ (p : NonzeroZeroIndex f → ℕ) (g : ℂ → ℂ),
      WeierstrassData (zeroLocation f) p ∧ Differentiable ℂ g ∧
      ∀ z : ℂ, z ≠ 0 → f z ≠ 0 →
        HasSum (fun i => 1 / (z - zeroLocation f i) +
          ∑ k ∈ Finset.Icc 1 (p i), z ^ (k-1) / zeroLocation f i ^ k)
          (logDeriv f z - ((analyticOrderNatAt f 0:ℂ) / z + deriv g z)) := by
  obtain ⟨p,g,H,hg,he⟩ := weierstrass_factorization hf hne
  refine ⟨p,g,H,hg,fun z h₀ hz => ?_⟩
  have hn (i : NonzeroZeroIndex f) : z ≠ zeroLocation f i := by
    rintro rfl
    exact hz (apply_zeroLocation hf i)
  have hs := H.hasSum_logDeriv hn
  rw [logDeriv_of_weierstrass_factorization H hg he h₀ hn, add_sub_cancel_left, hs.tsum_eq]
  exact hs

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
