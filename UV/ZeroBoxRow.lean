import UV.ZeroBoxPhase

/-! Induction on the original inverse variation, including the last unmarked resolvent and the mixed derivatives of the endpoint phase. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator SchwartzMap ComplexInnerProductSpace
variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {E : Type} {q : Z → E → V}

variable {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [DecidableEq K] {H : RootedHopping ι} {m : ℝ} {r : Z → ℝ}

variable [Nonempty ι]

theorem route_regular (U : CTShift H m r P K) (hm : 0<m) (hr : Measurable r)
    (hr' : Continuous r) (hS : ∀ i,Continuous (U.shift i))
    {a : Z → P → ℂ} (ha : ∀ vs,Regular q (fun s => ctJet vs (a s) 0))
    {x : Z → RootMomentum} (hx : Measurable x) (hc : Continuous x)
    (hD : ∀ v vs i j,∀ z,(∀ e,point (q z e)≠0) →
      ContinuousAt (fun s => ctJet (v::vs) (U.D i j s (x s)) 0) z)
    (w : CTVariation P) (i j : K) :
    Regular q (fun s => U.openRoute (a s) s (x s) w i j) := by
  refine ⟨U.open_bound hm hr (fun vs => (ha vs).1) hx w i j,?_⟩
  intro z hz
  have greenC (l : K) : Continuous (fun s => U.green l s (x s)) :=
    (H.inverse_continuous hm).comp (hr'.prodMk (hc.add (hS l)))
  induction w generalizing i with
  | root vs =>
    exact (greenC i).continuousAt.mul (((ha vs).2 z hz).smul continuousAt_const)
  | neg b hb => exact (hb i).neg
  | add b c hb hc' => exact (hb i).add (hc' i)
  | insert v vs b hb =>
    simp only [CTShift.openRoute]
    exact tendsto_finset_sum _ fun k _ =>
      ((greenC i).continuousAt.mul (hD v vs i k z hz)).mul (hb k)

local notation "Slot" => EuclideanSpace ℂ ι
variable {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)

include hv ha in
theorem elementary_row (U : CTShift H m r P K) (hm : 0<m) (hr : Measurable r)
    (hr' : Continuous r) (hS : ∀ i,Continuous (U.shift i)) (e : CTExternal ι Z P K)
    (hn : ∀ i,Continuous (e.ends.frequency i)) (hp : ∀ i,Continuous (e.ends.momentum i))
    (hx : Continuous e.root)
    (hD : ∀ v vs i j,∀ z,(∀ l,point (q z l)≠0) →
      ContinuousAt (fun s => ctJet (v::vs) (U.D i j s (e.root s)) 0) z)
    (hb : Regular q (fun z => (e.bra z).val)) (hc : Regular q (fun z => (e.ket z).val)) :
    Regular q (U.openAmplitude (e.ends.phase g a) e.root e.labels e.row e.column e.bra e.ket) :=
  (route_regular U hm hr hr' hS (endpoint_jets g hv ha e.ends hn hp)
    e.measurable hx hD (.mixed e.labels) e.row e.column).entry hb hc

end UV.BoxLimit