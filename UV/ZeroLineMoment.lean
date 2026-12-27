import UV.ZeroHopField
import UV.ContinueRelativeSpectralObstruction

/-! A single diagonal entry on the positive carrier eigenspace
suffices to test a positive matrix measure. Only a fourth-power
column bound is used here. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.ContinueRelativeSpectralMoment

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (P : Measure Ω) [IsProbabilityMeasure P] {m : ℝ} (hm : 0 < m)
  {R : H →L[ℂ] H} (hR : MassIdentity m R)
  {Y : Ω → H →L[ℂ] H} (hs : ∀ y, skewReal (Y y)) (h : StronglyMeasurable Y)

def diagonal (R : H →L[ℂ] H) (Y : Ω → H →L[ℂ] H) (f : H) : ℂ :=
  ∫ y, ⟪f,openLine R (Y y) f⟫ ∂P

include hm hR hs h

theorem line_square (f : H) :
    MemLp (fun y => openLine R (Y y) f) 2 P := by
  have hc : Continuous (fun T : H →L[ℂ] H => T f) := continuous_id.clm_apply continuous_const
  exact MemLp.of_bound (hc.comp_stronglyMeasurable
    (line_measurable hm hR _ hs h)).aestronglyMeasurable (‖f‖/m)
    (ae_of_all _ fun y => line_bound hm hR (hs y) f)

theorem diagonal_strict (inj : Function.Injective R) (f : H) {c : ℂ} (hc : R f = c • f)
    (hn : ¬ ∀ᵐ y ∂P, Y y (R f) = 0) :
    diagonal P R Y f ≠ ⟪f,R f⟫ := by
  intro he
  have ha := relative_resolvent_ae_eq_of_diagonal_eq hm f (R f) c hc
    (line_square P hm hR hs h f) (ae_of_all _ fun y => line_mass hm hR (hs y) f) (hR f) he
  apply hn
  filter_upwards [ha] with y hy
  exact (line_equal_iff hm hR (hs y) inj f).mp hy

theorem diagonal_error (f : H) (hf : ‖f‖ = 1) (t : ℝ) (ht : 0 ≤ t)
    {B : Ω → ℝ} (hb : Integrable B P) (hg : ∀ y, t * ‖Y y (R f)‖ ≤ B y) :
    t * ‖diagonal P R Y f - ⟪f,R f⟫‖ ≤ (∫ y, B y ∂P) / m := by
  have hj : Integrable (fun y => ⟪f,openLine R (Y y) f⟫) P :=
    ((line_square P hm hR hs h f).integrable (by norm_num)).const_inner (𝕜 := ℂ) f
  have he : diagonal P R Y f - ⟪f,R f⟫ =
      ∫ y, ⟪f,openLine R (Y y) f⟫ - ⟪f,R f⟫ ∂P := by
    rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul,diagonal]
  rw [he,←Real.norm_of_nonneg ht,←norm_smul,←integral_smul,div_eq_mul_inv,←integral_mul_const]
  refine norm_integral_le_of_norm_le (hb.mul_const m⁻¹) (ae_of_all _ fun y => ?_)
  rw [norm_smul,Real.norm_of_nonneg ht,←inner_sub_right,←div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) ht).trans
  rw [hf,one_mul]
  exact (mul_le_mul_of_nonneg_left (line_gap hm hR (hs y) f) ht).trans
    (by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (hg y) hm.le)

end UV.RelativeSpectrum