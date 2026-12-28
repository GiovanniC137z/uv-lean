import UV.OpticalEndpointSourceVolume

/-! Three independent spatial Gaussian increments of variance 2a² have exactly the charged spinor heat multiplier in the chosen orthonormal carrier frame. -/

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
open CircleClock RadialCut
open ProbabilityTheory

def displacement (a : ℝ) := gaussianReal 0 ⟨2*a^2,by positivity⟩
def displacementLaw (a : ℝ) := Measure.pi (fun _ : Fin 3=>displacement a)
def displacementEnd (x : Spatial) (z : Fin 3→ℝ) :=
  ∏ i : Fin 3, UV.openingFourierWave (x i) (z i)

theorem displacement_coordinate (k a : ℝ) :
    (∫ z,UV.openingFourierWave k z ∂displacement a)=(exp (-(a^2)*k^2):ℂ) := by
  rw [show (∫ z,UV.openingFourierWave k z ∂displacement a)=charFun (displacement a) k from (charFun_apply_real _).symm]
  rw [displacement,charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem displacement_symbol (x : Spatial) (a : ℝ) :
    (∫ z,displacementEnd x z ∂displacementLaw a)=(exp (-(a^2)*‖x‖^2):ℂ) := by
  haveI : IsProbabilityMeasure (displacement a) := by unfold displacement; infer_instance
  unfold displacementEnd displacementLaw
  rw [integral_fintype_prod_eq_prod (fun i : Fin 3=>UV.openingFourierWave (x i))]
  simp only [displacement_coordinate,←Complex.ofReal_prod,←Real.exp_sum,
    EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Finset.mul_sum]

theorem displacement_spin {r : ℝ} (hr : 0<r) (x : Spatial) :
    M.constitutive.zoomSymbol M.constitutive.spinSeed r x =
      (M.g*(∫ z,displacementEnd x z ∂displacementLaw (M.constitutive.width r)).re) • x := by
  rw [displacement_symbol,Complex.ofReal_re,M.constitutive_symbol hr]

end Model

end UV.OpticalMoment
