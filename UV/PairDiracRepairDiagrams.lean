import UV.PairDiracRepairLabels

/-! Terms of the finite electric expansion. The constructors encode the two classes of reduced words, their contacts, charge endpoint phases, balance masks, Wick products and finite spin contractions. Convergence is a conclusion for all such terms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {X : Type} [MeasurableSpace X]

inductive Diagram (p : Parameters) : {Y : Type} → [MeasurableSpace Y] →
    Measure Y → (X → Y → ℂ) → List (Leg X) → Prop where
  | unit : Diagram p (Measure.dirac ()) (fun (_ : X) (_ : Unit) => 1) []
  | loop (n : ℕ) (D : ℕ → Reading X) {r : ℕ} (hr : r<n+2) (hh : (D r).event.hop) :
      Diagram p (traceLaw n) (loopValue p n D) (loopEnds n D)
  | path {Y : Type} [MeasurableSpace Y] {n : ℕ} (D : Fin n → Reading X)
      (s : Times Y n) (f g : Packet X) (ν : Measure Y) [IsFiniteMeasure ν] :
      Diagram p (Measure.count.prod ν) (pathValue p D s f g) (chainEnds D)
  | phase {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l}
      (d : Leg X) (hd : d.kind = .coulomb) {t : ℝ} (ht : t∈Icc 0 p.T)
      (h : Diagram p μ A l) :
      Diagram p μ (fun x y => gauss p.a d t x*A x y) (d :: l)
  | mask {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l}
      {b : X → ℂ} (hm : Measurable b) (hb : ∀ x,‖b x‖ ≤ 1)
      (h : Diagram p μ A l) :
      Diagram p μ (fun x y => b x*A x y) l
  | scalar {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l}
      (z : ℂ) (h : Diagram p μ A l) : Diagram p μ (fun x y => z*A x y) l
  | append {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν] {A B l d}
      (h : Diagram p μ A l) (k : Diagram p ν B d) :
      Diagram p (μ.prod ν) (fun x y => A x y.1 * B x y.2) (l++d)
  | add {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A B l}
      (h : Diagram p μ A l) (k : Diagram p μ B l) :
      Diagram p μ (fun x y => A x y + B x y) l
  | rotate {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {A l d}
      (hp : List.Perm l d) (h : Diagram p μ A l) : Diagram p μ A d

theorem Diagram.estimate {p : Parameters} {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {A : X → Y → ℂ} {l} (h : Diagram p μ A l) : Estimate μ A (cost p.a l) := by
  induction h with
  | unit => exact Estimate.unit X
  | loop n D hr hh =>
    exact (physical_loop p n D hr hh).same (fun x => (loop_cost p n D x).symm)
  | path D s f g ν =>
    exact (physical_path p D s f g ν).same (fun x => (chain_cost p D x).symm)
  | phase d hd ht _ ih => exact attach_phase p.ha d hd ht ih
  | mask hm hb _ ih => exact attach_mask ih hm hb
  | scalar z _ ih => exact ih.scale z
  | append _ _ ih ik => exact (ih.mult ik).same (fun x => (cost_append p.a _ _ x).symm)
  | add _ _ ih ik => exact ih.plus ik
  | rotate hp _ ih => exact ih.same (cost_perm p.a hp)

end UV.FixedShell
