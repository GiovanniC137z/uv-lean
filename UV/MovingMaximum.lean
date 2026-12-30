import UV.MovingBarrier

/-! The normalized mode has a uniformly large maximum beyond the moving tip. No compactness or comparison constant for the eigenvectors is postulated. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


theorem normalized_peak (hf : Continuous F) (hm : 0<M)
    (hu : ∀ y∈Ioc (0:ℝ) 1, F y≤M)
    (hc : Continuous ψ) (ho : ψ 1=0) (hp : ∀ y∈Ioo (0:ℝ) 1,0<ψ y)
    (hn : (∫ y,F y*ψ y^2 ∂radialMeasure)=1) (hx : x∈Ioo (0:ℝ) 1)
    (le : ∀ r∈Icc (0:ℝ) x,ψ r≤ψ x) :
    ∃ y∈Ico x 1, M⁻¹≤ψ y^2 := by
  obtain ⟨y,hy,maxi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.2.le)
    hc.continuousOn
  have hb := (hp x hx).trans_le (maxi (left_mem_Icc.mpr hx.2.le))
  have hy1 : y<1 := lt_of_le_of_ne hy.2 fun h => (by rw [h,ho] at hb; exact lt_irrefl _ hb)
  refine ⟨y,⟨hy.1,hy1⟩,?_⟩
  have hw : ∀ᵐ s ∂radialMeasure,F s*ψ s^2≤M*ψ y^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0≤ψ s := by
      rcases hs.2.eq_or_lt with h|h
      · rw [h,ho]
      exact (hp s ⟨hs.1,h⟩).le
    have hs1 : ψ s≤ψ y := by
      rcases le_total s x with h|h
      · exact (le s ⟨hs.1.le,h⟩).trans (maxi (left_mem_Icc.mpr hx.2.le))
      exact maxi ⟨h,hs.2⟩
    exact mul_le_mul (hu s hs) (pow_le_pow_left₀ hs0 hs1 2) (sq_nonneg _) hm.le
  have hI := integral_mono_ae ((hf.mul (hc.pow 2)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (integrable_const _) hw
  rw [hn] at hI
  norm_num [integral_const,Measure.real,radialMeasure, Measure.restrict_apply_univ,
    Real.volume_Ioc] at hI
  exact (inv_le_iff_one_le_mul₀ hm).mpr (by rwa [mul_comm])

end UV.MovingCollar
