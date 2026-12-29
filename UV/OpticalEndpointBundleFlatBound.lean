import UV.OpticalEndpointBundleBasis
import UV.OpticalEndpointBundleDefect
import UV.OpticalEndpointBundleField
import UV.OpticalEndpointCircleStrict

/-! The unmarked vacuum and its short-time defect have a common bound in terms of the radial cost, with constants unchanged on a half-slab. -/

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

def fieldRate := (S.D.cost*1*gain 0)^2*M.spatialConstant
theorem field_nn : 0≤M.fieldRate S := mul_nonneg (sq_nonneg _) M.spatialConstant_nn
theorem field_same : M.half.fieldRate S=M.fieldRate S := by rfl

variable (w:Rotor.Cell)
theorem flat_budget (q:M.History) (h:M.inside q.1) :
    M.chargeCost (M.flatEntry S q w) M.meshLaw≤M.fieldRate S*M.B q.1 := by
  rw [flatEntry,dif_pos h]
  exact ((M.baseData S 0).base (M.baseTrial q w)).unmarked.total h

theorem flat_bound (q:M.History) (h:M.inside q.1) :
    ‖M.flatDet S q w‖≤exp (M.T*(M.fieldRate S*M.B q.1)) := by
  apply (M.off_det _ _ _).trans
  rw [M.slab_volume,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (M.flat_budget S w q h) M.ht.le

theorem flat_defect (q:M.History) (h:M.inside q.1) :
    ‖M.flatDet S q w-1‖≤exp (M.T*(M.fieldRate S*M.B q.1))-1 := by
  apply (M.off_defect _ _ _).trans
  exact sub_le_sub (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (M.flat_budget S w q h) M.ht.le)) le_rfl

def flatAmp (v:State) (q:M.History) := M.entrance v q*M.flatDet S q w
def flatForm (v u:State) (q:M.History) := M.flatAmp S w v q*u (M.endAt M.T q)
def flatPair (v u:State) := ∫ q,M.flatForm S w v u q ∂M.geometry

theorem flatAmp_m (v:State) : Measurable (M.flatAmp S w v) := by
  unfold flatAmp
  exact (M.entrance_m v).mul ((M.flatDet_m S).of_uncurry_right (y:=w))
theorem flatForm_m (v u:State) : Measurable (M.flatForm S w v u) :=
  (M.flatAmp_m S w v).mul ((state_m u).comp (M.end_m _))

theorem flat_roof (v u:State) (q:M.History) (h:M.inside q.1) :
    ‖M.flatForm S w v u q‖≤M.roof v u (M.T*M.fieldRate S) q := by
  rw [flatForm,flatAmp,mul_right_comm]
  apply M.under_roof
  rw [mul_assoc]
  exact M.flat_bound S w q h

theorem flat_integrable (v u:State) : Integrable (M.flatForm S w v u) M.geometry := by
  obtain ⟨_,_,b⟩:=M.roof_bound (M.T*M.fieldRate S)
  exact (b v u).1.mono' (M.flatForm_m S w v u).aestronglyMeasurable
    (M.good_geo.mono fun q h=>M.flat_roof S w v u q h)

end Model

end UV.OpticalMoment
