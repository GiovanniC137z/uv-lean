import UV.OpticalEndpointInteriorConclusion

/-! Nonnegative radial preparations in every angular sector have strictly positive mass even when the supports at the two ends are disjoint. -/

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


def angularEnds (j:ℤ) (v w:RadialL2) (p:M.Path):=ENNReal.ofReal ‖M.external v w j p‖
def angularSlab (j:ℤ) (v w:RadialL2):=M.law.withDensity (M.angularEnds j v w)

theorem angularEnds_m (j:ℤ) (v w:RadialL2):Measurable (M.angularEnds j v w):=
  (M.external_m _ _ _).norm.ennreal_ofReal

theorem angularEnds_nn (j:ℤ) (v w:RadialL2) (p:M.Path):
    ‖M.external v w j p‖=M.angular j p*(ratio v (p.val 0)*ratio w (p.val M.T)):=by
  rw [external,norm_mul,norm_mul,Complex.norm_conj,read_norm,read_norm,Complex.norm_real,
    Real.norm_of_nonneg (M.angular_bound j p).1.le]
  ring

theorem angular_live (j:ℤ) {v w:RadialL2} (hv:v≠0) (hw:w≠0):
    0<M.angularSlab j v w univ:=by
  rw [angularSlab,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  refine pos_of_ne_zero fun h => InteriorHeat.pair_nonzero M.ht hv hw ?_
  filter_upwards [(lintegral_eq_zero_iff (M.angularEnds_m j v w)).mp h] with p hp
  have z:‖M.external v w j p‖=0:=le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (norm_nonneg _)
  rw [M.angularEnds_nn] at z
  exact (mul_eq_zero.mp z).resolve_left (M.angular_bound j p).1.ne'

theorem angular_le (j:ℤ) (v w:RadialL2):M.angularSlab j v w≤M.neutralSlab v w:=by
  apply Measure.le_iff.mpr
  intro s hs
  rw [angularSlab,neutralSlab,withDensity_apply _ hs,withDensity_apply _ hs]
  refine lintegral_mono fun p=>ENNReal.ofReal_le_ofReal ?_
  rw [angularEnds_nn,ends_read]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (neg_le_neg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (M.clock_pos p)))))
    (mul_nonneg (ratio_nn ..) (ratio_nn ..))


end Model

end UV.OpticalMoment
