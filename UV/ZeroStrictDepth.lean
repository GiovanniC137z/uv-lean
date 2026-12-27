import UV.ZeroMeasuredDepth

/-! Only an upper density bound in a neighborhood of zero is needed.
The probability can even have singular components outside that
neighborhood. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace



def tipCap (K A r : ℝ) := K*r^4*exp (-A/r^3)

def StrictTip (μ : Measure DepthPoint) : Prop :=
  ∃ K A δ : ℝ, 0 ≤ K ∧ 0 < A ∧ 0 < δ ∧
    μ.restrict {r | r.val ≤ δ} ≤
      volume.withDensity (fun r : DepthPoint => ENNReal.ofReal (tipCap K A r.val))

theorem cap_integrable {K A : ℝ} (hK : 0 ≤ K) (hA : 0 < A) :
    IntegrableOn (tipCap K A) (Ioc 0 1) := by
  have hc : IntegrableOn (fun _ => K) (Ioc (0:ℝ) 1) := integrableOn_const (by simp)
  apply Integrable.mono' hc
    (by unfold tipCap; fun_prop)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have h := hr.1
  unfold tipCap
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (by positivity)))).trans
    (mul_le_of_le_one_right hK (pow_le_one₀ h.le hr.2))

theorem strict_rapid (μ : Measure DepthPoint) [IsFiniteMeasure μ]
    (h : StrictTip μ) : RapidDepth μ := by
  obtain ⟨K,A,δ,hK,hA,hδ,hm⟩ := h
  intro C hC n
  let F := fun r : DepthPoint => exp (C/r.val^2)*(r.val⁻¹)^n
  have hw := cap_integrable hK hA
  have hi : IntegrableOn (fun r => tipCap K A r * exp (C/r^2) * (r⁻¹)^n) (Ioc (0:ℝ) 1) :=
    UV.ThermalPair.thermal_depth_moments (A:=A) (B:=A/2) (by linarith)
      (by positivity) hK hδ (Z₀:=exp (C*(2*C/A)^2)) (exp_pos _).le (tipCap K A)
      (fun r => exp (C/r^2)) hw (fun r _ => by unfold tipCap; positivity)
      (fun _ _ _ => le_rfl) (by fun_prop) (fun r hr => ⟨(exp_pos _).le,
        UV.RevisionSpectrum.radial_quadratic_absorption hA hC hr.1⟩) n
  let S := {r : DepthPoint | r.val ≤ δ}
  have ha : IntegrableOn F S μ := by
    apply Integrable.mono_measure _ hm
    have hp (r : DepthPoint) : 0 ≤ tipCap K A r.val := by unfold tipCap; positivity
    apply (integrable_withDensity_iff_integrable_smul₀'
      ((integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hw).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [F,Function.comp_apply,ENNReal.toReal_ofReal (hp _),smul_eq_mul,mul_assoc] using
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hi
  have hb : IntegrableOn F Sᶜ μ := by
    apply (integrable_const (μ:=μ.restrict Sᶜ) (exp (C/δ^2)*(δ⁻¹)^n)).mono'
      (by exact (by unfold F; fun_prop : Measurable F).aestronglyMeasurable)
    have hs : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
    filter_upwards [ae_restrict_mem hs.compl] with r hr
    have hd : δ ≤ r.val := le_of_not_ge (show ¬ r.val ≤ δ from hr)
    have ht := r.property.1
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  exact integrableOn_univ.mp (by simpa only [Set.union_compl_self] using ha.union hb)

end UV.RelativeSoft.FlatPhoton