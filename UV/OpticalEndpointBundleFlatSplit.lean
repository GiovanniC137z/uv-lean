import UV.OpticalEndpointBundleFlatBound
import UV.OpticalEndpointBundleLower
import UV.OpticalEndpointBundleRelayAct

/-! The physical polar path restricted to the two half-slabs supplies the exact two chart entries of the determinant. Its reflected vacuum term has the same radial majorant. -/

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
variable (w:Rotor.Cell)

def lowerVac (q:M.History):=
  M.half.flatDet S (M.segment false q) w*conj (M.half.flatDet S (M.segment true q) w)
theorem lower_form (v:State) (q:M.History) :
    M.reflected (M.half.flatAmp S w v) q=M.entrance v q*v (M.endAt M.T q)*M.lowerVac S w q := by
  simp only [reflected,flatAmp,entrance,if_true,M.edge_left,M.edge_right,map_mul,
    starRingEnd_self_apply,lowerVac]
  ring

theorem lower_int (v:State) :
    Integrable (M.reflected (M.half.flatAmp S w v)) M.geometry := by
  obtain ⟨_,_,b⟩:=M.roof_bound (M.half.T*M.fieldRate S)
  apply (b v v).1.mono' (M.reflected_m (M.half.flatAmp_m S w v)).aestronglyMeasurable
  filter_upwards [M.good_geo] with q h
  rw [M.lower_form]
  apply M.under_roof
  rw [lowerVac,norm_mul,Complex.norm_conj]
  apply (mul_le_mul (M.half.flat_bound S w (M.segment false q) (M.cut_inside _ h false))
    (M.half.flat_bound S w (M.segment true q) (M.cut_inside _ h true))
    (norm_nonneg _) (exp_nonneg _)).trans
  rw [←Real.exp_add,←mul_add,←mul_add,M.field_same]
  change exp (M.half.T*(M.fieldRate S*(M.half.B (M.cut false q.1)+
    M.half.B (M.cut true q.1))))≤_
  rw [M.B_halves,mul_assoc]

def conversion (q:M.History) := M.relay M.meshLaw (M.flatEntry S q w) M.defaultBasis

theorem conversion_m {I:Type} [Countable I] (d:HilbertBasis I ℂ (Lp ℂ 2 M.meshLaw)) :
    Action (M.conversion S w) :=
  M.relay_action M.meshLaw M.defaultBasis d
    ((M.flat_family S).comp (g:=fun x=>(x,w)) (measurable_id.prodMk measurable_const))

theorem lower_exact {I:Type} [DecidableEq I] (d:HilbertBasis I ℂ (Lp ℂ 2 M.meshLaw))
    (v:State) (q:M.History) (h:M.inside q.1) :
    M.flatForm S w v v q=M.reflected (M.half.flatAmp S w v) q*
      mixed d (M.half.conversion S w (M.segment false q))
        (M.half.conversion S w (M.segment true q)) := by
  have e:M.flatDet S q w=M.lowerVac S w q*
      mixed d (M.half.conversion S w (M.segment false q))
        (M.half.conversion S w (M.segment true q)):=
    M.reflected_slab M.meshLaw _ _ _ M.defaultBasis M.half.defaultBasis d
      (M.field_halved S w false q h) (M.field_halved S w true q h)
  rw [flatForm,flatAmp,e,M.lower_form]
  ring

end Model

end UV.OpticalMoment
