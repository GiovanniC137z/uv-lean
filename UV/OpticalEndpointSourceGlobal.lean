import UV.OpticalEndpointSourceDisplacement
import UV.OpticalEndpointSourceBerezin

/-! Every measured transverse occurrence has its leg factor. Products for arbitrary finite lists of attachments remain bounded by one, even at shared insertions. -/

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
open CircleClock RadialCut
variable {n : ℕ} (w : Bool)

def responseWeight (A : List (Bundle n)) (z : Modes4 n) :=
  (A.map fun a=>M.bundleWeight w a z).prod
theorem response_m (A : List (Bundle n)) : Measurable (M.responseWeight w A) := by
  induction A with
  | nil => exact measurable_const
  | cons a A ih => exact (M.bundle_m w a).mul ih
theorem response_le (A : List (Bundle n)) (z : Modes4 n) :
    ‖M.responseWeight w A z‖≤1 := by
  induction A with
  | nil => exact norm_one.le
  | cons a A ih =>
    change ‖M.bundleWeight w a z*M.responseWeight w A z‖≤1
    rw [norm_mul]
    exact mul_le_one₀ (M.bundle_le w a z) (norm_nonneg _) ih
theorem response_append (A B : List (Bundle n)) (z : Modes4 n) :
    M.responseWeight w (A++B) z=M.responseWeight w A z*M.responseWeight w B z := by
  rw [responseWeight,responseWeight,responseWeight,List.map_append,List.prod_append]

def withBoundary (q : M.Shifting) (A : List (Bundle q.n)) : M.Shifting :=
  {q with
    F:=fun x=>M.responseWeight w A x.1.2.2*q.F x
    incidence:=.factor q.incidence (Mask.fixed _ (fun x=>M.responseWeight w A x.1.2.2)
      ((M.response_m w A).comp measurable_fst.snd.snd) zero_le_one (fun x=>M.response_le w A x.1.2.2))}

theorem boundary_applied (q : M.Shifting) (A : List (Bundle q.n)) (l : ℤ) (N : ℕ)
    (v u : State) (x : M.PolarInput q.aux q.carrier q.n) :
    M.insertion l N (M.withBoundary w q A).F v u x =
      M.responseWeight w A x.2.2.1 * M.insertion l N q.F v u x := mul_left_comm ..

theorem plain_maxwell (q : M.Shifting) (A : List (Bundle q.n)) :
    M.withBoundary false q A=q := by
  have e : M.responseWeight false A=(fun _=>1) := by
    funext z
    simp only [responseWeight,M.maxwell_bundle,List.prod_map_one]
  unfold withBoundary
  simp only [e,one_mul]

end Model

end UV.OpticalMoment
