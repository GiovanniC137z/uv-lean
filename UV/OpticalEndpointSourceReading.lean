import UV.OpticalEndpointSourceCovariance

/-! Mode by mode the constrained connection is a Dirac law on the extension graph. Transverse and Gauss ends use the same optical depth, also at distinct times. -/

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
variable (w : Bool)

def localRead (p : M.Path) (t : ℝ) (z : Photon) :=
  Measure.dirac (constitutiveExtension ‖M.momentum z.1‖ (UV.openingFourierWave z.2 t) (M.aperture p t))

theorem delta_read (p : M.Path) (t : ℝ) (z : Photon) (F : ℂ→ℂ) :
    (∫ x,F x ∂M.localRead p t z)=F (M.spaceEnd p t z) := by
  rw [localRead,integral_dirac,constitutiveExtension,spaceEnd,neg_mul,mul_comm ‖M.momentum z.1‖]

theorem constrained_primitive (p : M.Path) (t : ℝ) (z : Photon) :
    HasDerivAt (fun s=>M.primitive p s z) (∫ x,x ∂M.localRead p t z) t := by
  rw [M.delta_read]
  exact M.gauge_derivative p z t

def boundaryPower : Tip→ℕ
  | .space=>1
  | _=>0

def boundaryEnd (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (a : Tip) :=
  (M.adjust w z:ℂ)^(boundaryPower a)*M.oriented e p t z a

theorem transverse_weight (p : M.Path) (s t : ℝ) (z : Photon) :
    M.boundaryEnd w false p s z .space*M.boundaryEnd w true p t z .space =
      M.spaceEnd p s z*conj (M.spaceEnd p t z)*(M.boundaryLine w z:ℂ) := by
  simp only [boundaryEnd,boundaryPower,pow_one]
  rw [mul_mul_mul_comm,M.transverse_pair,←(M.adjust_band w z).2.2]
  push_cast
  ring

theorem gauss_weight (p : M.Path) (s t : ℝ) (z : Photon) :
    M.boundaryEnd w false p s z .gauss*M.boundaryEnd w true p t z .gauss =
      (if z.1=0 then 0 else M.primitive p s z * conj (M.primitive p t z)/(‖M.momentum z.1‖:ℂ)^2) := by
  simp only [boundaryEnd,boundaryPower,pow_zero,one_mul,M.instantaneous_pair]

end Model

end UV.OpticalMoment
