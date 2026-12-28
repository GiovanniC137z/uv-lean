import UV.OpticalEndpointRestore

/-! Two differently sampled spacetime ends yield the common Maxwell or instantaneous Gauss covariance. The only excluded harmonic mode is the spatial zero mode. -/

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
variable {cal : Bool} (M : Model cal)

def spaceEnd (p : M.Path) (t : ℝ) (z : Photon) :=
  (exp (-(M.aperture p t*‖M.momentum z.1‖)):ℂ)*UV.openingFourierWave z.2 t

theorem transverse_pair (p : M.Path) (s t : ℝ) (z : Photon) :
    M.oriented false p s z .space*M.oriented true p t z .space =
      M.spaceEnd p s z*conj (M.spaceEnd p t z)*(M.lineT z:ℂ) := by
  have h : (sqrt (M.lineT z):ℂ)*(sqrt (M.lineT z):ℂ)=(M.lineT z:ℂ) := by
    rw [←Complex.ofReal_mul,←sq,sq_sqrt (M.lineT_nn _)]
  simp only [oriented,Bool.false_eq_true,if_false,if_true,readField,spaceEnd,aperture,
    map_mul,Complex.conj_ofReal]
  conv_rhs => rw [←h]
  ring

theorem instantaneous_pair (p : M.Path) (s t : ℝ) (z : Photon) :
    M.oriented false p s z .gauss*M.oriented true p t z .gauss =
      (if z.1=0 then 0 else M.primitive p s z * conj (M.primitive p t z) /
        (‖M.momentum z.1‖:ℂ)^2) := by
  by_cases a:z.1=0
  · simp [oriented,readField,halfG,a]
  simp [oriented,readField,halfG,a,sq,div_mul_div_comm]

theorem interval_pair (p : M.Path) (s t u v : ℝ) (z : Photon) :
    (M.halfG p t z-M.halfG p s z)*conj (M.halfG p v z-M.halfG p u z)=
      (if z.1=0 then 0 else scalarEnd (M.aperture p) s t z.2 (M.momentum z.1) *
        conj (scalarEnd (M.aperture p) u v z.2 (M.momentum z.1)) / (‖M.momentum z.1‖:ℂ)^2) := by
  rw [gauss_link,gauss_link]
  split <;> simp [sq,div_mul_div_comm]

theorem gauge_derivative (p : M.Path) (z : Photon) (t : ℝ) :
    HasDerivAt (fun s=>M.primitive p s z) (M.spaceEnd p t z) t := by
  have h : Continuous (M.aperture p) := M.width_c.comp p.val.continuous
  have c := (Complex.continuous_ofReal.comp (continuous_exp.comp
    (h.neg.mul (continuous_const (y:=‖M.momentum z.1‖))))).mul
      (UV.opening_fourier_wave_continuous z.2)
  have e:=intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable (μ:=volume) 0 t) (c.aestronglyMeasurable.stronglyMeasurableAtFilter)
    c.continuousAt
  simpa only [primitive,scalarEnd,intervalAmplitude,spaceEnd,neg_mul,Function.comp_apply] using e

end Model

end UV.OpticalMoment
