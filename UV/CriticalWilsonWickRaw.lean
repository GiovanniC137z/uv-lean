import UV.CriticalWilsonModel
import UV.CriticalWilsonWickLabels
import UV.ZeroFlatCovariance
import UV.ZeroSignedField

/-! The two independent real standing waves form a single signed pair. Their undamped tensor uses the physical reciprocal momentum of the period cell. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open private transverse_neg from UV.MarkedFourierWick
variable (D:ChordFrame)

theorem mom_neg (k:MeanZeroMode) : D.mom (reflectMode k) = -D.mom k:=by
  change D.mom (-k.val) = _
  simpa using D.sub 0 k.val

def slotWeight (k:MeanZeroMode) (u:UnitVector V) (j:Fin 4) :=
  ((√2 * compressedMaxwellWeight (fun _ => 1) (D.mom k) u j:ℝ):ℂ)

theorem leg_slots (k:MeanZeroMode) (u:UnitVector V) (X:Sample) :
    (FlatPhoton.raw D k u X:ℂ)=∑ j,slotWeight D k u j*X (slot k j):=by
  simp only [slotWeight,FlatPhoton.raw,compressedGaussianPhoton,Complex.ofReal_sum,Complex.ofReal_mul]

def matrixCov (k:MeanZeroMode) (u v:UnitVector V):ℂ:=
  (wilsonTransverseEntry u v (D.mom k)/‖D.mom k‖^2:ℝ)

theorem tensor_neg (k:MeanZeroMode) (u v:UnitVector V):
    matrixCov D (reflectMode k) u v=matrixCov D k u v:=by
  rw [matrixCov,matrixCov,mom_neg,transverse_neg,norm_neg]

theorem complex_cov (k l:MeanZeroMode) (u v:UnitVector V):
    Integrable (fun X=>(FlatPhoton.raw D k u X:ℂ)*(FlatPhoton.raw D l v X:ℂ)) μ ∧
    (∫ X,(FlatPhoton.raw D k u X:ℂ)*(FlatPhoton.raw D l v X:ℂ) ∂μ)=
      if k=l then matrixCov D k u v else 0:=by
  simp_rw [←Complex.ofReal_mul]
  refine ⟨(raw_pair_integrable D k l u v).ofReal,?_⟩
  rw [integral_complex_ofReal]
  by_cases h:k=l
  · subst l
    simp only [FlatPhoton.raw]
    rw [compressed_gaussian_photon_covariance (slot k)
      (fun _ _ e=>congrArg (fun i:ModeSlot 4=>i.2.2) e)]
    simp [matrixCov,WilsonPhotonPolarizations.maxwell,wilsonPhotonDensity,div_eq_mul_inv]
  rw [if_neg h,raw_separate D k l u v h,Complex.ofReal_zero]

def leg (k:MeanZeroMode) (u:UnitVector V) (X:Sample):ℂ:=
  quadrature k true * (FlatPhoton.raw D k u X:ℂ) +
    quadrature (reflectMode k) false * (FlatPhoton.raw D (reflectMode k) u X:ℂ)


end UV.CriticalWilson
