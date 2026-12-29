import UV.OpticalEndpointOrderedUnfold
import UV.OpticalEndpointPhysical

/-! Exact Fourier multiplier on the moving cell with the graph's independent unit-vector Wilson directions and fractions. The heat lapse is evaluated at the original hop time. -/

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


open UV.FixedShell Submodule
theorem marked_symbol (hb:M.E.b=0) (r:ℝ) :
    twoBandSpatialHop M.g (M.spread r)=M.zoomSymbol M.scalarSeed r := by
  funext x
  rw [M.zero_symbol hb,twoBandSpatialHop,M.spread_sq,symbol,hb,pow_zero,mul_one,neg_mul]

theorem lifted_marks (hb:M.E.b=0) (p:M.Path) {t:ℝ} (ht:t∈Icc 0 M.T)
    (x:Spatial) {d:ℕ} (u:Directions d) (b:Spatial) (q:Fin d→Spatial) (k:Site) :
    (∫ y,∑' n,twoBandFourierLinkKernel M.g (M.lapseAt p t) u b q (M.momentum k)
      (M.cord x y n) ∂M.cellLaw)=
      ↑(∫ s,mark (M.zoomSymbol M.scalarSeed (p.val t)) u
        (M.momentum k+(b+∑ i,s i • q i)) ∂twoBandPathFractions d:ℝ) := by
  rw [M.marked_cell,twoBandGaussianWilsonMark,twoBandGaussianMarkAverage,lapseAt,M.clip_self ht,
    M.marked_symbol hb]
  rfl

theorem spatial_mode (k:Site) (x u:Spatial) (e:UnitVector Spatial) :
    Complex.I*(inner ℝ e.val u:ℂ)*M.flatMean k x u=
      M.placeWave k x*twoBandLineMode e (M.momentum k) u := by
  rw [flatMean,intervalIntegral.integral_of_le zero_le_one,twoBandLineMode,
    integral_Icc_eq_integral_Ioc,←integral_const_mul,←integral_const_mul,real_inner_comm e.val]
  apply integral_congr_ae
  filter_upwards with s
  have d:M.placeWave k (x+s • u)=M.placeWave k x*twoBandDisplacementWave (M.momentum k) (s • u):=by
    rw [placeWave,placeWave,twoBandDisplacementWave,inner_add_right,
      Complex.ofReal_add,add_mul,Complex.exp_add,real_inner_comm (M.momentum k) (s • u)]
  rw [d]
  ring

theorem source_axis (k:Site) (i:Fin 3) (u:Spatial) :
    inner ℝ (M.projected k i) u=inner ℝ (UV.SlabPhoton.Vacuum.axis i).val
      ((ℝ ∙ M.momentum k)ᗮ.starProjection u) := by
  exact (ℝ ∙ M.momentum k)ᗮ.starProjection_isSymmetric _ _

end Model

end UV.OpticalMoment
