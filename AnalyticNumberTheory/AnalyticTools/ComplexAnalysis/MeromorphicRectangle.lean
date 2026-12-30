import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LocalResidue
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HigherCauchy

/-! # The residue theorem on a rectangle for arbitrary meromorphic functions -/

noncomputable section
open Complex Set Filter
open scoped Topology Classical

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {p : ℂ} {a b c d : ℝ}

/-- The local principal part of a meromorphic germ can be represented
using an entire numerator. This permits integration on a large contour
even if the original Laurent expansion is valid only on a small disk. -/
theorem exists_entire_principalPart (hf : MeromorphicAt f p) :
    ∃ (k : ℕ) (P h : ℂ → ℂ), (∀ z, AnalyticAt ℂ P z) ∧ AnalyticAt ℂ h p ∧
      f =ᶠ[𝓝[≠] p] fun z => P z / (z-p)^(k+1) + h z := by
  obtain ⟨k, g, hg, he⟩ := exists_poleNumerator hf
  let G := fun z => g (p+z)
  have hG : AnalyticAt ℂ G 0 :=
    hg.comp_of_eq (f := fun z => p+z) (by fun_prop) (add_zero p)
  obtain ⟨H, hH, hGT⟩ := hG.exists_eq_sum_add_pow_mul (k+1)
  let P := fun z : ℂ => ∑ i ∈ Finset.range (k+1),
    ((z-p)^i / (i.factorial : ℂ)) * iteratedDeriv i G 0
  refine ⟨k, P, fun z => H (z-p), ?_,
    hH.comp_of_eq (f := fun z => z-p) (by fun_prop) (sub_self p), ?_⟩
  · intro z
    unfold P
    exact Finset.analyticAt_fun_sum _ fun i _ => by fun_prop
  filter_upwards [he, self_mem_nhdsWithin] with z hz hne
  change z ≠ p at hne
  have ht : g z = P z + (z-p)^(k+1) * H (z-p) := by
    simpa only [P, smul_eq_mul, show G (z-p) = g z by simp [G]] using hGT (z-p)
  rw [hz, ht, add_div, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne))]

/-- Residue theorem for a prescribed finite list of interior singularities.
The order need not be known and removable points may be included. -/
theorem rectangleBoundary_eq_sum_residueAt (hab : a < b) (hcd : c < d) (Z : Finset ℂ)
    (hZ : ∀ p ∈ Z, p.re ∈ Ioo a b ∧ p.im ∈ Ioo c d)
    (hreg : ∀ z ∈ Icc a b ×ℂ Icc c d, z ∉ Z → DifferentiableAt ℂ f z)
    (hpole : ∀ p ∈ Z, MeromorphicAt f p) :
    rectangleBoundary f ⟨a,c⟩ ⟨b,d⟩ = 2*Real.pi*I*∑ p ∈ Z, residueAt f p := by
  choose! k P h hP hh he using fun p hp => exists_entire_principalPart (hpole p hp)
  let L := fun p z : ℂ => P p z / (z-p)^(k p + 1)
  have hd (p : ℂ) (hp : p ∈ Z) (z : ℂ) (hn : z ≠ p) : DifferentiableAt ℂ (L p) z :=
    (hP p hp z).differentiableAt.div ((differentiableAt_id.sub_const p).pow _)
      (pow_ne_zero _ (sub_ne_zero.mpr hn))
  rw [rectangleBoundary_eq_sum_principalParts hab hcd Z L hZ hreg hd
    (fun p hp => ⟨h p, hh p hp, he p hp⟩), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [residueAt_of_principalPart (k p) (hP p hp p) (hh p hp) (he p hp), ← mul_div_assoc]
  exact rectangleBoundary_cauchy_pow (k p) (fun z _ => hP p hp z)
    (hZ p hp).1.1 (hZ p hp).1.2 (hZ p hp).2.1 (hZ p hp).2.2

/-- Nonanalytic points of a meromorphic function on a compact set form
a finite set. A removable point with a noncanonical value may be included. -/
def compactSingularities {K : Set ℂ} (hK : IsCompact K) (hf : MeromorphicOn f K) : Finset ℂ :=
  (hK.finite_sdiff_of_mem_codiscreteWithin hf.analyticAt_mem_codiscreteWithin).toFinset

/-- Membership criterion for the finite singular set. -/
@[simp] theorem mem_compactSingularities {K : Set ℂ} (hK : IsCompact K) (hf : MeromorphicOn f K) :
    p ∈ compactSingularities hK hf ↔ p ∈ K ∧ ¬ AnalyticAt ℂ f p := by
  simp [compactSingularities]

/-- For a meromorphic function on a closed rectangle, regular on the
boundary, the finite list of interior singularities is automatic. -/
theorem rectangleBoundary_meromorphic (hab : a < b) (hcd : c < d)
    (hf : MeromorphicOn f (Icc a b ×ℂ Icc c d))
    (hedge : ∀ z ∈ Icc a b ×ℂ Icc c d, z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d → AnalyticAt ℂ f z) :
    rectangleBoundary f ⟨a,c⟩ ⟨b,d⟩ =
      2*Real.pi*I*∑ p ∈ compactSingularities (isCompact_Icc.reProdIm isCompact_Icc) hf,
        residueAt f p := by
  apply rectangleBoundary_eq_sum_residueAt hab hcd
  · intro p hp
    obtain ⟨hm, hn⟩ := (mem_compactSingularities _ _).mp hp
    have h := mt (hedge p hm) hn
    rw [Complex.mem_reProdIm] at hm
    exact ⟨⟨lt_of_le_of_ne hm.1.1 (fun he => h (.inl he.symm)),
      lt_of_le_of_ne hm.1.2 (fun he => h (.inr (.inl he)))⟩,
      lt_of_le_of_ne hm.2.1 (fun he => h (.inr (.inr (.inl he.symm)))),
      lt_of_le_of_ne hm.2.2 (fun he => h (.inr (.inr (.inr he))))⟩
  · intro z hz hn
    exact (of_not_not fun h => hn ((mem_compactSingularities _ _).mpr ⟨hz,h⟩) :
      AnalyticAt ℂ f z).differentiableAt
  · exact fun p hp => hf p ((mem_compactSingularities _ _).mp hp).1

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
