import UV.OpticalEndpointPhases
import UV.OpticalEndpointUnsplit
import UV.PairDiracRepairWilson

/-! Physical Wilson coefficients with any number of simultaneous markings. Each routed transverse insertion contributes a derivative at a translated momentum and one moving readout. The scalar ends come from endpoint phases and do not change the derivative order. -/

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

open UV.FixedShell
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [MeasurableSpace X] {n d : ℕ}

def wilsonValue (F : Spatial→E) (L : E→L[ℝ] ℂ)
    (s : M.Base X n→Spatial) (D : FixedShell.Chord (M.Base X n) d)
    (A B : Bundle n) (q : M.Point X ℝ n) :=
  let t:=q.2.1
  let p:=q.1.1
  let x:=M.momentum q.2.2+(s q.1+shift D q.1)
  L (mark (M.zoomSymbol F (p.val t)) (axis D q.1) x) *
    (M.fields false A p t q.1.2.2*M.fields true B p t q.1.2.2)

theorem chord_rule {s : M.Base X n→Spatial} (hs : Measurable s)
    (D : FixedShell.Chord (M.Base X n) d) (A B : Bundle n) (eq : d=degree A+degree B)
    (F : Spatial→E) (h : ContDiff ℝ ∞ F) (L : E→L[ℝ] ℂ)
    (b : ∃ C : ℝ,0≤C ∧ ∀ r (w : Directions d) x,‖mark (M.zoomSymbol F r) w x‖≤C*M.envelope r x*M.pulse r^d) :
    ∃ H : M.Vertex X n,M.unsplit (some H) A B=M.wilsonValue F L s D A B := by
  let i (q : M.Base X n) := fun j=>(D j).mode q
  have m : Measurable i := measurable_pi_lambda _ fun j=>(D j).measurable
  let u (a : Fin d→FixedShell.Site) : Directions d := fun j=>(D j).direction (a j)
  obtain ⟨H,c⟩:=M.vertex_rule m u (hs.add (shift_meas D)) F h L b
  refine ⟨H,funext fun q=>?_⟩
  simp only [unsplit,localValue,c]
  unfold wilsonValue
  dsimp only
  rw [residual_exact _ _ h,M.transverse_count,M.transverse_count]
  unfold chord
  change M.residual F L _ (axis D q.1) _*_ = _
  rw [show (M.pulse (q.1.1.val q.2.1):ℂ)^d =
    (M.pulse (q.1.1.val q.2.1):ℂ)^degree A*(M.pulse (q.1.1.val q.2.1):ℂ)^degree B
    from by rw [←pow_add,eq]]
  ring

end Model

end UV.OpticalMoment
