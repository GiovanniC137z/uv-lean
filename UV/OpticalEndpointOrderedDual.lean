import UV.OpticalEndpointOrderedPoisson
import UV.OpticalEndpointOrderedVolume
import UV.OpticalEndpointOrderedState

/-! Exact equality of the reciprocal heat sum and the image kernel on the rectangular cell. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


theorem place_sub (k:Site) (x y:Spatial) :
    M.placeWave k (x-y)=M.placeWave k x*conj (M.placeWave k y) := by
  rw [placeWave,placeWave,placeWave,inner_sub_right,Complex.ofReal_sub,
    sub_mul,sub_eq_add_neg,Complex.exp_add,←Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem dual_heat {w:ℝ} (h:0<w) (x y:Spatial) :
    HasSum (fun k=>(M.modeGauss w k:ℂ)*M.placeWave k x*conj (M.placeWave k y))
      ((M.cellSize:ℂ)*(M.images w x y:ℂ)) := by
  have t:=M.theta_three h (x-y)
  have u (k:Site) : M.liftedDensity w x y (siteLift k)=
      ((4*π*w^2)^(3/2:ℝ))⁻¹ * M.allImageTerm w (x-y) k := by
    rw [liftedDensity,M.lift_site,twoBandDisplacementDensity,allImageTerm,
      show y-x+orderedTorusMomentum M.period k=orderedTorusMomentum M.period k-(x-y) by abel]
    ring_nf
  have e:M.images w x y=((4*π*w^2)^(3/2:ℝ))⁻¹*(∑' k,M.allImageTerm w (x-y) k):=by
    change (∑' l,M.liftedDensity w x y l)=_
    rw [←siteLift.tsum_eq (M.liftedDensity w x y)]
    simp_rw [u,tsum_mul_left]
  rw [e,←Complex.ofReal_mul,←mul_assoc,←M.density_factor h]
  exact t.congr_fun fun k=>by rw [M.place_sub,mul_assoc]

theorem gauss_sum {w:ℝ} (h:0<w) : Summable (M.modeGauss w) := by
  have v:=(M.theta_three h 0).summable.norm
  simp only [norm_mul,M.placeWave_unit,mul_one,Complex.norm_real,
    modeGauss,Real.norm_of_nonneg (exp_nonneg _)] at v
  exact v

theorem image_empty (p:M.Path) (t:ℝ) (x y:Spatial) :
    M.allImages p noField 0 (t,x,y)=(M.g:ℂ)*(M.images (M.lapseAt p t) x y:ℂ) := by
  change _=(M.g:ℂ)*((∑' n,M.liftedDensity (M.lapseAt p t) x y n:ℝ):ℂ)
  simp only [allImages,oneImage,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    mul_one,Complex.ofReal_mul,Complex.ofReal_tsum,tsum_mul_left]

end Model

end UV.OpticalMoment
