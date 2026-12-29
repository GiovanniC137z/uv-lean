import UV.OpticalEndpointBundleConeLimit
import UV.OpticalEndpointBundleGramStep
import UV.OpticalEndpointBundleAction

/-! Every spatial Gram minor is reflection positive. Cauchy–Binet gives finite sums of half-path squares before removing the common spatial projection. -/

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


open Magnetic
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J:Type} [DecidableEq J] [Countable J] (d:HilbertBasis J ℂ H)
  (U:M.half.History→H→L[ℂ]H) (a:Action U)

def minorPath (s:Finset J) (q:M.History) :=
  gramMinor d (U (M.segment false q)) (U (M.segment true q)) s

def rowTest (s t:Finset J) (r:RoutingRowSet t s) (x:M.half.History) :=
  ((schurBetween d d t s (U x)).submatrix (fun i=>(routingRowEnum r i).1) id).det

include a
omit [Countable J] in
theorem rowTest_m (s t:Finset J) (r:RoutingRowSet t s) : Measurable (M.rowTest d U s t r) := by
  unfold rowTest
  simp only [Matrix.det_apply,Matrix.submatrix_apply,schurBetween]
  apply Finset.measurable_sum
  intro σ _
  simp only [Units.smul_def,zsmul_eq_mul]
  exact measurable_const.mul (Finset.measurable_prod _ fun i _=>
    (stronglyMeasurable_const.inner (a _)).measurable)

omit [Countable J] in
theorem gram_test (s t:Finset J) :
    M.reflGood (fun q=>gramStep d (U (M.segment false q)) (U (M.segment true q)) s t) := by
  have e:=M.refl_pure_sum _ (M.rowTest_m d U a s t)
  simp only [gram_matrix,gram_rows]
  exact e

omit [Countable J] [DecidableEq J] in
theorem expense_m (s:Finset J) : Measurable (fun x=>expense d (U x) s) :=
  Finset.measurable_prod _ fun _ _=>(a _).norm.measurable

omit [Countable J] in
theorem minor_price (s:Finset J) :
    M.halfPrice (M.minorPath d U s) (fun x=>expense d (U x) s) :=
  ⟨M.expense_m d U a s, fun _=>Finset.prod_nonneg fun _ _=>norm_nonneg _,
    fun _=>gram_cap ..⟩

theorem minor_good (s:Finset J) : M.reflGood (M.minorPath d U s) := by
  apply M.refl_limit (A:=fun x=>expense d (U x) s) _ (M.gram_test d U a s)
  · exact fun t=>⟨M.expense_m d U a s, fun _=>Finset.prod_nonneg fun _ _=>norm_nonneg _,
      fun _=>gram_step_bound ..⟩
  exact fun _=>gram_step_limit ..

end Model

end UV.OpticalMoment
