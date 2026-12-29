import UV.OpticalEndpointBundleStatic

/-! Restriction in the magnetic bundle leaves the reference transport, transition functions, bias and every spatial displacement unchanged. Angular characters are evaluated on the same restricted path. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

variable (S:Static)

theorem half_density : M.half.spatialConstant=M.spatialConstant := by rfl

theorem magnetic_cut (P:Parallel) (β:Spatial) (r:Bool) (q:M.History)
    {t:ℝ} (h:t∈Icc 0 M.half.T) (x y:Mesh) (k:LiftIndex) :
    M.half.magneticHop (M.cut r q.1) P β t x y k=
      M.magneticHop q.1 P β (M.foldTime r t) x y k := by
  have b:M.half.lapseAt (M.cut r q.1) t=M.lapseAt q.1 (M.foldTime r t):=by
    rw [lapseAt,lapseAt,M.half.clip_self h,foldTime,M.clip_self (M.toward r h),M.cut_val _ _ h]
    rfl
  simp only [magneticHop,matrixLift,oneImage,b]
  rfl

theorem field_cut (w:Rotor.Cell) (r:Bool) (q:M.History) {t:ℝ} (h:t∈Icc 0 M.half.T)
    (x y:Mesh) (k:LiftIndex) :
    M.half.fieldLift S (M.segment r q) w t x y k=
      M.fieldLift S q w (M.foldTime r t) x y k := by
  change M.half.shift S.l (M.segment r q) t*
    S.D.apply (M.half.magneticHop (M.cut r q.1) S.P (Rotor.bias S.L w)) t x y k=
    M.shift S.l q (M.foldTime r t)*
      S.D.apply (M.magneticHop q.1 S.P (Rotor.bias S.L w)) (M.foldTime r t) x y k
  rw [shift,shift,M.segment_angle r q h]
  apply congrArg (_*·)
  unfold Intertwiner.apply
  refine Finset.sum_congr rfl fun ij _=>?_
  rw [M.magnetic_cut _ _ _ _ h,S.fixed ij t (M.foldTime r t)]

theorem field_halved (w:Rotor.Cell) (r:Bool) (q:M.History) (h:M.inside q.1) :
    M.halved (M.flatEntry S q w) r (M.half.flatEntry S (M.segment r q) w) := by
  intro t ht x y
  rw [M.flat_read S q w h,M.half.flat_read _ _ _ (M.cut_inside _ h r)]
  unfold periodize
  change (if x.1∈M.cell ∧ y.1∈M.cell then _ else _) =
    if x.1∈M.cell ∧ y.1∈M.cell then _ else _
  split
  · exact tsum_congr fun k=>(M.field_cut S w r q (Ioo_subset_Icc_self ht) x y k).symm
  rfl

end Model

end UV.OpticalMoment
