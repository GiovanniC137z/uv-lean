import UV.HeatLinkMaxwellField
import UV.HeatLinkChargeVacuum

/-! The standard period-2π transverse Maxwell readout and the vacuum
partition on one common positive radial depth. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMaxwell

private theorem coefficient_parameter {Y : Type*} [MeasurableSpace Y] {r : Y → ℝ} {X : Y → Sample}
    (hr : Measurable r) (hX : Measurable X) (k : MeanZeroMode) (u : UnitVector OSFourSpace) :
    Measurable (fun z => readCoefficient (r z) k u (X z)) := by
  unfold readCoefficient rawCoefficient compressedGaussianPhoton
  apply (Real.continuous_exp.measurable.comp (hr.neg.mul_const _)).mul
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul ((sample_meas (slot k a)).comp hX)

theorem component_parameter {Y : Type*} [MeasurableSpace Y] {r : Y → ℝ} {X : Y → Sample}
    {x : Y → OSFourSpace} (hr : Measurable r) (hp : ∀ z, 0<r z) (hX : Measurable X)
    (hx : Measurable x) (u : UnitVector OSFourSpace) :
    Measurable (fun z => component (r z) u (X z) (coverPoint (x z))) := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset MeanZeroMode))
    (fun t => Finset.measurable_sum t (fun k _ => (coefficient_parameter hr hX k u).smul
      ((modeOnCover_contDiff k 1).continuous.measurable.comp hx)))
  apply tendsto_pi_nhds.mpr; intro z
  have h := ((term_summable (hp z) u (X z)).of_norm.hasSum).mapL (ContinuousMap.evalCLM ℝ (coverPoint (x z)))
  change HasSum (fun k => term (r z) u (X z) k (coverPoint (x z))) (component (r z) u (X z) (coverPoint (x z))) at h
  simpa only [term,ContinuousMap.smul_apply,realTorusMode_cover_eq] using h

theorem field_joint_measurable (s : ℝ) : Measurable (fun p : (DepthPoint × Sample) × OSFourSpace =>
    field s p.1.1 p.1.2 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp
  exact measurable_pi_lambda _ fun i => (measurable_const (a := s)).mul
    (component_parameter (measurable_subtype_coe.comp measurable_fst.fst) (fun p => p.1.1.property.1)
      measurable_fst.snd measurable_snd (osAxis i))

/-- These readouts use normalized real Haar modes. Multiplying the field by
the inverse square root of the cell volume implements Lebesgue-normalized modes. -/
theorem maxwell_vacuum (s : ℝ) {m α d q E : ℝ} (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q)
    (u g : ℝ → ℝ) (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (hu : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r) (hg : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hn : (∫ r in Ioc (0:ℝ) 1, u r^2)=1)
    (hregime : 3*α<d-1 ∨ (d-1=3*α ∧ volume.real (ZSpan.fundamentalDomain periodBasis)/(32*π^2*m^2)≤2*q/(d-1)))
    {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace periodBasis)) :
    let F := vacuumDensity periodBasis α m u (A := fun z : DepthPoint × Sample => field s z.1 z.2)
      (fun z => (field_smooth s z.1.property.1 z.2).continuous) basis
    (∀ e, Integrable (F e) (volume.prod (commonGaussian 4)) ∧
      1≤∫ z, F e z ∂volume.prod (commonGaussian 4)) ∧
      Continuous (fun e => ∫ z, F e z ∂volume.prod (commonGaussian 4)) :=
  vacuum_charge_law (A := fun z : DepthPoint × Sample => field s z.1 z.2) (commonGaussian 4) periodBasis hm hα hd hq u g huc hz hp hu hg hn hregime
    (field_joint_measurable s) _ (fun z => field_periodic s z.1 z.2) basis

end UV.HeatLinkMaxwell
