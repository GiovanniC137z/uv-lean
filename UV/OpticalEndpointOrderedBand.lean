import UV.OpticalEndpointOrderedDual
import UV.OpticalEndpointOrderedStretch

/-! Fourier transport of one hopping step. No constancy of the radial path between visits is used. -/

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


open SlabKernel
variable (p:M.Path) (k:Site)
def fixedSymbol (t:ℝ) : ℂ := (M.g:ℂ)*(M.modeGauss (M.lapseAt p t) k:ℂ)
theorem fixedSymbol_m : Measurable (M.fixedSymbol p k) := by
  have u:Measurable (M.lapseAt p):=measurable_const.mul
    (M.pulse_cont.measurable.comp (p.val.continuous.measurable.comp M.clip_m))
  unfold fixedSymbol modeGauss
  fun_prop

theorem fixedSymbol_le (t:ℝ) : ‖M.fixedSymbol p k t‖≤|M.g| := by
  rw [fixedSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    modeGauss,Real.norm_of_nonneg (exp_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

theorem fixedSymbol_actual (hb:M.E.b=0) (bias:M.bias=0) {t:ℝ} (ht:t∈Icc 0 M.T) :
    M.fixedSymbol p k t=M.field p (fun _=>1) k t := by
  simp only [fixedSymbol,modeGauss,lapseAt,M.clip_self ht,M.spread_sq,field,drive,
    charged,bias,add_zero,symbol,hb,pow_zero,mul_one,neg_mul,Complex.ofReal_mul]

def band (i:Bool) : Bounded ℝ where
  val t s:=M.directSlot i t s * M.fixedSymbol p k s
  measurable:=(M.timeSlots.bareSlot_m i measurable_fst measurable_snd).mul
    ((M.fixedSymbol_m p k).comp measurable_snd)
  bound:=|M.g|
  nonneg:=abs_nonneg _
  bounded x y:=by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((M.timeSlots.bareSlot_le ..).trans
      (M.timeSlots.bareDecay_range ..).2)).trans (M.fixedSymbol_le ..)

def transport (K:Bounded TwoBandPoint) (A:Bounded ℝ) :=
  ∀ t x,x∈M.cell→∀ s,(∫ y,K.val (t,x) (s,y)*M.placeWave k y ∂M.cellLaw)=
    A.val t s*M.placeWave k x

theorem heat_transform (t:ℝ) (x:Spatial) :
    (∫ y, (M.g:ℂ)*(M.images (M.lapseAt p t) x y:ℂ)*M.placeWave k y ∂M.cellLaw)=
      M.fixedSymbol p k t*M.placeWave k x := by
  let w:=M.lapseAt p t
  have h:=M.lapseAt_pos p t
  let f:=fun z=>twoBandDisplacementWave (M.momentum k) z * (M.g*twoBandDisplacementDensity w z:ℂ)
  have a:Integrable f:=by
    have i:=twoBand_displacement_density_moment M.g h 0
    refine i.mono' (by unfold f twoBandDisplacementDensity twoBandDisplacementWave;fun_prop) ?_
    filter_upwards with z
    rw [pow_zero,one_mul]
    exact (norm_mul ..).le.trans (by rw [twoBand_displacement_wave_norm,one_mul])
  have b:(∫ z,f z)=M.fixedSymbol p k t:=by
    simpa only [fixedSymbol,modeGauss,f,w,twoBandSpatialHop,Complex.ofReal_mul]
      using twoBand_displacement_fourier M.g h (M.momentum k)
  rw [←b,←M.lifted_integral a x,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  change (M.g:ℂ)*((∑' n,M.liftedDensity w x y n:ℝ):ℂ)*_=_
  rw [Complex.ofReal_tsum,←tsum_mul_left,←tsum_mul_right,←tsum_mul_right]
  apply tsum_congr
  intro n
  have e:twoBandDisplacementWave (M.momentum k) (M.cord x y n)*M.placeWave k x=M.placeWave k y:=by
    rw [twoBandDisplacementWave,real_inner_comm]
    change M.placeWave k (y-x+M.cover n)*_=_
    rw [M.place_period,placeWave,placeWave,←Complex.exp_add,placeWave,
      ←add_mul,←Complex.ofReal_add,←inner_add_right,sub_add_cancel]
  change _=twoBandDisplacementWave _ _*((M.g:ℂ)*(M.liftedDensity w x y n:ℂ))*_
  rw [mul_right_comm (twoBandDisplacementWave ..),e,mul_comm]

theorem band_transport (hp:M.inside p) (i:Bool) :
    M.transport k (M.slabHop p noField 0 hp i) (M.band p k i) := by
  intro t x hx s
  change _=M.directSlot i t s * M.fixedSymbol p k s * M.placeWave k x
  rw [mul_assoc,←M.heat_transform p k s x,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem M.cell_m] with y hy
  simp only [slabHop,edgeValue,stepSpace,if_pos (And.intro hx hy),M.image_empty,mul_assoc]

end Model

end UV.OpticalMoment
