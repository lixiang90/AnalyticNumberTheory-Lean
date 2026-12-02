import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalSimpleResidues

/-! # Two real simple poles between vertical lines -/

noncomputable section

open Complex Real Set Finset MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- For an analytic numerator g and poles at zero and p>0, the two
residues combine into the divided difference (g(p)−g(0))/p. -/
theorem integral_verticalLines_two_real_poles {g : ℂ → ℂ} {a b p D T : ℝ}
    (ha : a<0) (hp : 0<p) (hb : p<b) (hg : ∀ z : ℂ, z.re∈Icc a b → AnalyticAt ℂ g z)
    (K : ℂ → ℂ) (hK : ∀ z : ℂ, z≠0 → z≠(p:ℂ) → K z=g z/(z*(z-p)))
    (hI₁ : Integrable (fun t : ℝ => K ((a:ℂ)+t*I))) (hI₂ : Integrable (fun t : ℝ => K ((b:ℂ)+t*I)))
    (hd : ∀ x∈Icc a b, ∀ t : ℝ, T≤|t| → ‖K ((x:ℂ)+t*I)‖≤D/(1+t^2)) :
    (∫ t : ℝ,K ((b:ℂ)+t*I))-(∫ t : ℝ,K ((a:ℂ)+t*I))=2*π*((g p-g 0)/p) := by
  classical
  let Z : Finset ℂ := {0,(p:ℂ)}
  let r (z : ℂ) := if z=0 then g 0/(0-p) else g p/p
  have hpc : (p:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hm (z : ℂ) : z∈Z ↔ z=0 ∨ z=(p:ℂ) := by simp [Z]
  have hZ (z : ℂ) (hz : z∈Z) : z.re∈Ioo a b := by
    rcases (hm z).mp hz with rfl|rfl
    · simpa using And.intro ha (hp.trans hb)
    · simpa using And.intro (ha.trans hp) hb
  have hreg (z : ℂ) (hz : z.re∈Icc a b) (hne : z∉Z) : DifferentiableAt ℂ K z := by
    have hh := not_or.mp (fun h => hne ((hm z).mpr h))
    have heq : K =ᶠ[nhds z] fun w => g w/(w*(w-p)) := by
      filter_upwards [isOpen_ne.mem_nhds hh.1,isOpen_ne.mem_nhds hh.2] with w h₀ h₁ using hK w h₀ h₁
    exact (((hg z hz).differentiableAt.div (differentiableAt_id.mul (differentiableAt_id.sub_const _))
      (mul_ne_zero hh.1 (sub_ne_zero.mpr hh.2))).congr_of_eventuallyEq heq)
  have hres (z : ℂ) (hz : z∈Z) : HasSimplePrincipalPartAt K z (r z) := by
    rcases (hm z).mp hz with rfl|rfl
    · have hg' : AnalyticAt ℂ (fun w => g w/(w-p)) 0 :=
        (hg 0 ⟨by simpa using ha.le,by simpa using (hp.trans hb).le⟩).div (analyticAt_id.sub analyticAt_const) (by simpa using hpc)
      obtain ⟨u,hu,he⟩ := hasSimplePrincipalPartAt_div_sub hg'
      refine ⟨u,hu,?_⟩
      filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (t:={(0:ℂ)}ᶜ)
        (isOpen_ne.mem_nhds hpc.symm)] with w hew hw₀ hwp
      change w≠0 at hw₀
      change w≠(p:ℂ) at hwp
      rw [hK w hw₀ hwp]
      simpa [r,div_div,mul_comm] using hew
    · have hg' : AnalyticAt ℂ (fun w => g w/w) (p:ℂ) :=
        (hg _ ⟨by simpa using (ha.trans hp).le,by simpa using hb.le⟩).div analyticAt_id hpc
      obtain ⟨u,hu,he⟩ := hasSimplePrincipalPartAt_div_sub hg'
      refine ⟨u,hu,?_⟩
      filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (t:={(p:ℂ)}ᶜ)
        (isOpen_ne.mem_nhds hpc)] with w hew hwp hw₀
      change w≠0 at hw₀
      change w≠(p:ℂ) at hwp
      rw [hK w hw₀ hwp]
      simpa [r,hpc,div_div] using hew
  have HH := integral_verticalLines_sub_sum_residues (ha.trans (hp.trans hb)) Z r hZ hreg hres hI₁ hI₂ hd
  apply HH.trans
  congr 1
  simp [Z,r,hpc,Ne.symm hpc]; ring

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
