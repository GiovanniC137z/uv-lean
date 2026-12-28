import UV.OpticalEndpointModel

/-! A boundary atom and the positive sine continuum form an orthogonal direct sum. Each contraction carries its own copy of this measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

abbrev Beam := Photon × ℝ
abbrev normals : Measure ℝ := Measure.dirac 0 + volume.restrict (Ioi 0)
abbrev beamLaw := photonLaw.prod normals

def wall (η : ℝ) : ℝ := if η=0 then 1 else 0

theorem wall_m : Measurable wall :=
  Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const measurable_const

theorem wall_mass :
    (∫⁻ η, ENNReal.ofReal (wall η ^ 2) ∂normals)=1 := by
  rw [normals,lintegral_add_measure,lintegral_dirac]
  have h : (∫⁻ η in Ioi (0:ℝ),ENNReal.ofReal (wall η ^ 2))=0 := by
    rw [←lintegral_zero (μ:=volume.restrict (Ioi (0:ℝ)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
    simp [wall,(show 0<η from hη).ne']
  rw [h]
  simp [wall]

theorem diagonal_beam (F : Beam→ℝ≥0∞) (m : Measurable F) :
    (∫⁻ z,F z ∂beamLaw)=∫⁻ z,(F (z,0)+∫⁻ η in Ioi (0:ℝ),F (z,η)) ∂photonLaw := by
  rw [beamLaw,lintegral_prod _ m.aemeasurable]
  simp only [normals,lintegral_add_measure,lintegral_dirac]

end UV.OpticalMoment
