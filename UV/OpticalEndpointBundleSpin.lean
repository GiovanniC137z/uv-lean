import UV.OpticalEndpointBundleTransport

/-! Uniformly bounded finite spin maps act before periodization. Treating the input and output entries independently covers two-sided multiplication, with no positivity restriction on a marked hop. -/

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

structure Intertwiner where
  map:Slot × Slot→SpinLift
  m:∀ ij,lift_meas (map ij)
  C:ℝ
  nn:0≤C
  bd:∀ ij t x y k,‖map ij t x y k‖≤C

def Intertwiner.apply (D:Intertwiner) (F:SpinLift) : SpinLift :=
  fun t x y k=>∑ ij:Slot × Slot,D.map ij t x y k*F t (x.1,ij.1) (y.1,ij.2) k

def Intertwiner.cost (D:Intertwiner) := (Fintype.card (Slot × Slot):ℝ)*D.C

theorem BaseLift.mix {M:Model} {p:M.Path} {a:ℝ} {F:SpinLift}
    (q:M.BaseLift p a F) (D:Intertwiner) :
    M.BaseLift p (D.cost*a) (D.apply F) := by
  have w:=D.nn
  have u:=q.nn
  refine ⟨by unfold Intertwiner.cost;positivity,fun k=>?_,fun t x y k=>?_⟩
  · exact Finset.measurable_sum _ fun ij _=>(D.m ij k).mul
      ((q.m k).comp (measurable_fst.prodMk ((measurable_snd.fst.fst.prodMk measurable_const).prodMk
        (measurable_snd.snd.fst.prodMk measurable_const))))
  apply le_trans (norm_sum_le ..)
  let R:=M.spreadRate (p.val (M.clip t))
  let H:=M.liftedDensity (2*M.lapseAt p t) x.1 y.1 k
  refine le_trans (b:=∑ _ij:Slot × Slot,D.C*(a*R*H)) (Finset.sum_le_sum fun ij _=>?_) ?_
  · rw [norm_mul]
    exact mul_le_mul (D.bd ..) (q.bound t (x.1,ij.1) (y.1,ij.2) k) (norm_nonneg _) w
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Intertwiner.cost,R,H]
  exact le_of_eq (by ring)

end Model

end UV.OpticalMoment
