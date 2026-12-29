import UV.RelativisticFlightTowerSections

/-! A Lipschitz estimate for the ordinary two-slot determinant on every bounded Hilbert–Schmidt ball. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
open UV.ExpandedFredholm UV.WilsonCharge
open scoped Matrix.Norms.Frobenius
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  {I:Type} [Countable I] [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 μ))
  (V U A B:Bounded X)

def delta:Bounded X where
  val x y:=V.val x y-A.val x y
  measurable:=V.measurable.sub A.measurable
  bound:=V.bound+A.bound
  nonneg:=add_nonneg V.nonneg A.nonneg
  bounded x y:=(norm_sub_le _ _).trans (add_le_add (V.bounded x y) (A.bounded x y))

theorem delta_op:operator μ (delta V A)=operator μ V-operator μ A:=by
  ext f:1
  apply Lp.ext
  rw [ContinuousLinearMap.sub_apply]
  have h (x:X):SlabKernel.row μ (delta V A) x=SlabKernel.row μ V x-SlabKernel.row μ A x:=by
    apply Lp.ext
    filter_upwards [row_coe μ (delta V A) x,row_coe μ V x,row_coe μ A x,
      Lp.coeFn_sub (SlabKernel.row μ V x) (SlabKernel.row μ A x)] with y e m k a
    rw [a,e,Pi.sub_apply,m,k,delta,map_sub]
  filter_upwards [operator_pair_ae μ (delta V A) f,operator_pair_ae μ V f,operator_pair_ae μ A f,
    Lp.coeFn_sub (operator μ V f) (operator μ A f)] with x e m k a
  rw [a,e,Pi.sub_apply,m,k,h,inner_sub_left]

omit [Countable I] [DecidableEq I] in
theorem trunc_sub (s:Finset I × Finset I):
    truncation μ b V U s-truncation μ b A B s=truncation μ b (delta V A) (delta U B) s:=by
  ext i j
  cases i <;> cases j <;> simp [truncation,schurBetween,delta_op,inner_sub_right]

theorem difference:
    ‖relative μ b V U-relative μ b A B‖≤
      exp ((size μ A B+size μ (delta V A) (delta U B)+1)^2/2)*size μ (delta V A) (delta U B):=by
  apply le_of_tendsto' ((trunc_limit μ b V U).sub (trunc_limit μ b A B)).norm
  intro s
  apply (regularized_det_difference _ _).trans
  rw [trunc_sub]
  apply mul_le_mul _ (trunc_norm ..) (norm_nonneg _) (exp_nonneg _)
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add (add_le_add (trunc_norm ..) (trunc_norm ..)) le_rfl) _) (by norm_num)

end Tower

end Model

end UV.OpticalMoment
