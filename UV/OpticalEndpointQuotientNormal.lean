import UV.OpticalEndpointQuotientGenerate

/-! Local normal chart at every positive radius. The radial curve has unit speed at the base point. Neither derivative differentiates a sampled Brownian trajectory. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock UV.OmegaPolarization UV.FermionWick UV.MovingGauss
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

abbrev InteriorPoint := PositiveRadius × Theta
def liftedRadius (r : PositiveRadius) (t : ℝ) : PositiveRadius :=
  ⟨r.val * exp (t/r.val),mul_pos r.property (exp_pos _)⟩

def opticalChart : NormalChart InteriorPoint where
  curve i y t:=if i=0 then (liftedRadius y.1 t,y.2) else (y.1,y.2+(t:Theta))
  at_zero i y:=by
    by_cases h:i=0 <;> simp [h,liftedRadius]

theorem radius_deriv (r : PositiveRadius) :
    HasDerivAt (fun t=>(liftedRadius r t).val) 1 0 := by
  have h:=(((hasDerivAt_id (0:ℝ)).div_const r.val).exp).const_mul r.val
  have hr : (0:ℝ)<r.val:=r.property
  simpa [hr.ne',liftedRadius] using h

def apertureAt (y : InteriorPoint) := M.sampleRadius y.1
theorem apertureAt_m : Measurable M.apertureAt :=
  M.constitutive.width_meas.comp (measurable_subtype_coe.comp measurable_fst)
theorem apertureAt_pos (y : InteriorPoint) : 0<M.apertureAt y := M.radius_pos _

theorem apertureAt_diff (i : Fin 2) (y : InteriorPoint) :
    DifferentiableAt ℝ (fun t=>M.apertureAt (opticalChart.curve i y t)) 0 := by
  have c : DifferentiableAt ℝ (fun t=>(opticalChart.curve i y t).1.val) 0 := by
    by_cases h:i=0
    · simpa only [opticalChart,if_pos h] using (radius_deriv y.1).differentiableAt
    · simp only [opticalChart,if_neg h]
      exact differentiableAt_const _
  have h : (opticalChart.curve i y 0).1.val≠0 :=
    (opticalChart.curve i y 0).1.property.ne'
  have a (t : ℝ) : |(opticalChart.curve i y t).1.val|=(opticalChart.curve i y t).1.val :=
    abs_of_pos (opticalChart.curve i y t).1.property
  simp only [apertureAt,sampleRadius,width,a]
  exact (c.rpow_const (Or.inl h)).const_mul _

end Model

end UV.OpticalMoment
