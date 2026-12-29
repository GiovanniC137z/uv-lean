import UV.OpticalEndpointBundleDisplacement
import UV.OpticalEndpointBundleSpin

/-! Spatial contact product before any lift sum. A mark is measured against the actual displacement of that lift, including its winding. -/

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

structure Inserts (p:M.Path) (k:ℕ) (a:ℝ) (F:SpinLift) : Prop where
  nn:0≤a
  m:lift_meas F
  bd:∀ t x y j,‖F t x y j‖≤a*M.relativeLength p t x.1 y.1 j^k

def emptyLift : SpinLift := fun _ _ _ _=>1
def multiplyLift (F G:SpinLift) : SpinLift := fun t x y j=>F t x y j*G t x y j

theorem empty_marks (p:M.Path) : M.Inserts p 0 1 emptyLift :=
  ⟨zero_le_one,fun _=>measurable_const,fun _ _ _ _=>by simp [emptyLift]⟩

variable {a b:ℝ} {k l:ℕ} {F G:SpinLift}

theorem Inserts.combine {M:Model} {p:M.Path} (h:M.Inserts p k a F) (g:M.Inserts p l b G) :
    M.Inserts p (k+l) (a*b) (multiplyLift F G) := by
  refine ⟨mul_nonneg h.nn g.nn,fun j=>(h.m j).mul (g.m j),fun t x y j=>?_⟩
  rw [multiplyLift,norm_mul,pow_add]
  exact (mul_le_mul (h.bd t x y j) (g.bd t x y j) (norm_nonneg _)
    ((norm_nonneg _).trans (h.bd ..))).trans_eq (by ring)

theorem BaseLift.insert {M:Model} {p:M.Path} (h:M.BaseLift p a F) (g:M.Inserts p l b G) :
    M.Widened p (a*gain l*b) (multiplyLift F G) := by
  refine ⟨mul_nonneg (mul_nonneg h.nn (gain_nn _)) g.nn,fun j=>(h.m j).mul (g.m j),
    fun t x y j=>?_⟩
  rw [multiplyLift,norm_mul]
  refine (mul_le_mul (h.bound t x y j) (g.bd t x y j) (norm_nonneg _)
    ((norm_nonneg _).trans (h.bound ..))).trans ?_
  have w:=mul_le_mul_of_nonneg_left (M.scaled_image p t x.1 y.1 j l)
    (mul_nonneg (mul_nonneg h.nn (M.spreadRate_nn (p.val (M.clip t)))) g.nn)
  convert w using 1 <;> ring

theorem BaseLift.unmarked {M:Model} {p:M.Path} (h:M.BaseLift p a F) :
    M.Widened p (a*gain 0) F := by
  have e:multiplyLift F emptyLift=F:=by
    funext t x y j
    exact mul_one _
  simpa only [e,mul_one] using h.insert (M.empty_marks p)

end Model

end UV.OpticalMoment
