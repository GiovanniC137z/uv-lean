import UV.CTObserved
import UV.CTFieldObserve

/-! Before collecting endpoint factors, each incident mode is sampled
at its own signed four-momentum. Either end can be longitudinal. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]

theorem ct_observe_chart {t : Q → ℝ} {p : Q → Spatial} (ht : Measurable t) (hp : Measurable p) :
    Measurable (fun s => thinSpatialPoint (t s) (p s)) := by
  have chart : Continuous (fun q : ℝ × Spatial => thinSpatialPoint q.1 q.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  exact chart.measurable.comp (ht.prodMk hp)

namespace CTReadout

variable (L : CTReadout P) (z : ℂ) (e : UnitVector ThinCurrentPlane) (X : ThinCurrentPlane)
    {v : ℝ} (c : GradedGaugeCutoff v)

def sample (tag : Option RootedScalarEnd) (t : ℝ) (p : Spatial) : P :=
  let k := thinSpatialPoint t p
  let d := thinSpatialPoint 0 p
  match tag with
  | none => L.value (ctSelectedMode z k k X e)
  | some .low => L.value ((1-c.theta t) • ctSelectedMode z k d X rootedCarrier)
  | some .longitudinal => L.value (fun Y h => (c.theta t / t) • (z*(⟪d,h⟫:ℂ)*thinPlaneWave k Y))

def unitSample (tag : Option RootedScalarEnd) (t : ℝ) (p : Spatial) : P :=
  let k := thinSpatialPoint t p
  let d := thinSpatialPoint 0 p
  match tag with
  | none => L.value (ctNormalizedMode z k k X e)
  | some .low => L.value (ctNormalizedMode z k d X rootedCarrier)
  | some .longitudinal => L.value (ctRawMode z k (ctAxis d))

theorem observed (tag : Option RootedScalarEnd) {t : Q → ℝ} {p : Q → Spatial}
    (ht : Measurable t) (hp : Measurable p) :
    CTObserved (fun s => L.unitSample z e X tag (t s) (p s)) := by
  have k := ct_observe_chart ht hp
  have d := ct_observe_chart (measurable_const (a:=(0:ℝ))) hp
  match tag with
  | none => exact CTObserved.field L (ct_observe_normalized _ _ k k z e X)
  | some .low => exact CTObserved.field L (ct_observe_normalized _ _ k d z rootedCarrier X)
  | some .longitudinal => exact CTObserved.field L (ct_observe_raw_axis _ _ k d z)

def endKind (line : RootedPhotonLine) (side : Bool) : Option RootedScalarEnd :=
  match line with
  | .transverse .. => none
  | .coulomb l r => some (if side then l else r)

def observeLine (line : RootedPhotonLine) (side : Bool) (x : OSFourSpace) :=
  let y := orderedPhotonChart x
  L.sample z e X c (endKind line side) (if side then y.1 else -y.1) (if side then y.2 else -y.2)

def normalizeLine (line : RootedPhotonLine) (side : Bool) (x : OSFourSpace) :=
  let y := orderedPhotonChart x
  L.unitSample z e X (endKind line side) (if side then y.1 else -y.1) (if side then y.2 else -y.2)

theorem line_sample (line : RootedPhotonLine) (side : Bool) (x : OSFourSpace) :
    L.observeLine z e X c line side x =
    line.insertion c x side • L.normalizeLine z e X line side x := by
  cases line with
  | transverse i j =>
    cases side <;> simp [observeLine,normalizeLine,sample,unitSample,endKind,
      RootedPhotonLine.insertion,ct_transverse_readout]
  | coulomb a b =>
    cases side <;> cases a <;> cases b <;>
      simp only [observeLine,normalizeLine,sample,unitSample,endKind,RootedPhotonLine.insertion,
        if_true,Bool.false_eq_true,if_false,norm_neg,
        ct_scalar_readout,ct_longitudinal_readout]

theorem line_observed (line : RootedPhotonLine) (side : Bool) {x : Q → OSFourSpace}
    (hx : Measurable x) : CTObserved (fun s => L.normalizeLine z e X line side (x s)) := by
  have h := orderedPhotonChart.measurable.comp hx
  cases side
  · exact L.observed z e X _ h.fst.neg h.snd.neg
  · exact L.observed z e X _ h.fst h.snd

end CTReadout
end UV.SectorPlane
