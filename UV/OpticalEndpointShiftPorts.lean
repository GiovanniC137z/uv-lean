import UV.OpticalEndpointShiftNorm

/-! One independent pair of time ends per cut. Concatenation does not duplicate the path or angular average. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product
open UV.MovingChargedDepth
structure Ports (d:ℕ) where
  left : Fin d→ℝ→ℂ
  right : Fin d→ℝ→ℂ

namespace Ports
variable {a b d:ℕ} {Ω Ω':Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
def cost (P:Ports d) (T:ℝ) := ∏ i,edgePrice T (P.left i) (P.right i)
theorem cost_nn (P:Ports d) (T:ℝ) : 0≤P.cost T := Finset.prod_nonneg (fun _ _=>edge_nn ..)

def valid (P:Ports d) := (∀ i,proper (P.left i)) ∧ ∀ i,proper (P.right i)
def regular (P:Ω→Ports d) :=
  (∀ i,Measurable (fun q:Ω × ℝ=>(P q.1).left i q.2)) ∧
  (∀ i,Measurable (fun q:Ω × ℝ=>(P q.1).right i q.2))

theorem regular.comp {P:Ω→Ports d} (m:regular P) {f:Ω'→Ω} (h:Measurable f) :
    regular (fun x=>P (f x)) :=
  ⟨fun i=>(m.1 i).comp ((h.comp measurable_fst).prodMk measurable_snd),
   fun i=>(m.2 i).comp ((h.comp measurable_fst).prodMk measurable_snd)⟩
theorem regular.price {P:Ω→Ports d} (m:regular P) (T:ℝ) :
    Measurable (fun x=>(P x).cost T) :=
  Finset.measurable_prod _ fun i _=>edge_meas T
    (f:=fun x=>(P x).left i) (g:=fun x=>(P x).right i) (m.1 i) (m.2 i)

def add (P:Ports a) (Q:Ports b) : Ports (a+b) :=
  ⟨Fin.append P.left Q.left,Fin.append P.right Q.right⟩
theorem add_price (P:Ports a) (Q:Ports b) (T:ℝ) :
    (P.add Q).cost T=P.cost T*Q.cost T := by
  rw [cost,Fin.prod_univ_add]
  simp only [add,Fin.append_left,Fin.append_right,cost]
theorem valid.add {P:Ports a} {Q:Ports b} (p:P.valid) (q:Q.valid) : (P.add Q).valid := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i=>simpa only [Ports.add,Fin.append_left] using p.1 i
    | right i=>simpa only [Ports.add,Fin.append_right] using q.1 i
  · intro i
    cases i using Fin.addCases with
    | left i=>simpa only [Ports.add,Fin.append_left] using p.2 i
    | right i=>simpa only [Ports.add,Fin.append_right] using q.2 i
theorem regular.add {P:Ω→Ports a} {Q:Ω→Ports b} (p:regular P) (q:regular Q) :
    regular (fun x=>(P x).add (Q x)) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i=>simpa only [Ports.add,Fin.append_left] using p.1 i
    | right i=>simpa only [Ports.add,Fin.append_right] using q.1 i
  · intro i
    cases i using Fin.addCases with
    | left i=>simpa only [Ports.add,Fin.append_left] using p.2 i
    | right i=>simpa only [Ports.add,Fin.append_right] using q.2 i
def empty : Ports 0:=⟨Fin.elim0,Fin.elim0⟩
theorem empty_valid : empty.valid := ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
theorem empty_regular : regular (fun _:Ω=>empty) := ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
theorem empty_price (T:ℝ) : empty.cost T=1 := by simp [cost]
end Ports

end Product

end UV.OpticalMoment
