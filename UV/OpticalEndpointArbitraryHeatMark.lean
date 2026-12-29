import UV.OpticalEndpointArbitraryMode

/-! The ordinary scalar Gaussian and all its integrated Wilson derivatives on the active rank-one entry. -/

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


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator


theorem scalar_lift (hb:M.E.b=0) {r:ℝ} (hr:0<r) {d:ℕ} (u:Directions d)
    (b:Spatial) (q:Fin d→Spatial) (k:Spatial) (i j:Slot) (x:Spatial) :
    (∫ y,∑' n,M.markedLift u b q k (M.spread r) i j (M.cord x y n) ∂M.cellLaw)=
      scalarBit i j*Complex.ofReal (∫ s,mark (M.zoomSymbol M.scalarSeed r) u
        (k+(b+∑ l,s l • q l)) ∂twoBandPathFractions d) := by
  rw [M.lifted_integral (M.markedLift_i u b q k (M.spread_pos hr) i j)]
  simp only [markedLift,matrixWeight,hb,if_true]
  rw [integral_const_mul,twoBand_fourier_link_eq_gaussian_wilson_mark M.g (M.spread_pos hr),
    twoBandGaussianWilsonMark,twoBandGaussianMarkAverage,M.marked_symbol hb]
  rfl

theorem scalar_mode (hb:M.E.b=0) (p:M.Path) {t:ℝ} (ht:t∈Icc 0 M.T) (k:Site)
    {x:Spatial} (hx:x∈M.cell) (i j:Slot) :
    (∫ y,M.spatialStep p noField 0 t (x,i) (y,j)*M.placeWave k y ∂M.cellLaw)=
      M.placeWave k x*(scalarBit i j*(M.symbol (p.val t) (M.momentum k):ℂ)) := by
  rw [M.free_action p t k hx i j,lapseAt,M.clip_self ht,
    M.scalar_lift hb (p.property t ht)]
  simp [mark,iteratedFDeriv_zero_apply,M.zero_symbol hb]

end Model

end UV.OpticalMoment
