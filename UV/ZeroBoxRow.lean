import UV.ZeroBoxPhase

/-! Induction on the original inverse variation, including the last unmarked resolvent and the mixed derivatives of the endpoint phase. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 6000000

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
  have greenB (l : K) : CTBound (fun q => U.green l q (x q)) := by
    have harg : Measurable (fun q => (r q,x q+U.shift l q)) := hr.prodMk (hx.add (U.measurable l))
    have hc : Measurable (fun z : ℝ × RootMomentum => H.inverse m z.1 z.2) :=
      (H.inverse_continuous hm).measurable
    unfold CTShift.green
    refine ⟨?_,m⁻¹,fun q => ?_⟩
    · simpa only [Function.comp_def] using hc.comp harg
    exact (((H.data (x q + U.shift l q).2).scale (r q)).resolvent_bound hm (x q + U.shift l q).1).trans (twoBand_resolvent_bound hm 0 _).2
  have greenR (l : K) : Regular q (fun z => U.green l z (x z)) := by
    refine ⟨greenB l,fun z _ => ?_⟩
    have hp : Continuous (fun z => (r z,x z+U.shift l z)) := hr'.prodMk (hc.add (hS l))
    have h := (H.inverse_continuous hm).comp hp
    simp only [Function.comp_def] at h
    unfold CTShift.green
    exact h.continuousAt
  have markR (v : P) (vs : List P) (i k : K) :
      Regular q (fun z => ctJet (v::vs) (U.D i k z (x z)) 0) :=
    ⟨open_vertex (U.contact v vs i k) hx,hD v vs i k⟩
  induction w generalizing i with
  | root vs =>
    simp only [CTShift.openRoute]
    exact (greenR i).mul ((ha vs).smul (.const _))
  | neg b hb =>
    simp only [CTShift.openRoute]
    exact (hb i).neg
  | add b c hb hc' =>
    simp only [CTShift.openRoute]
    exact (hb i).add (hc' i)
  | insert v vs b hb =>
    simp only [CTShift.openRoute]
    exact Regular.sum _ (F:=fun k z => U.green i z (x z) *
      ctJet (v::vs) (U.D i k z (x z)) 0 * U.openRoute (a z) z (x z) b k j)
      fun k => ((greenR i).mul (markR v vs i k)).mul (hb k)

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