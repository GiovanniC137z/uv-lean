import UV.WilsonChargeBoundaryRoutedOrders
import UV.WilsonChargeCycleAverage
import UV.WilsonPreparedBoundaryTaylor
import UV.WilsonChargeOpenJetsFree

/-! Finite signed polynomials in marked Wilson hops. The two operations
are disjoint union and Cartesian product: repeated equal terms retain
their multiplicity. Each hop owns a positive number of positional marks. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open Classical
open private UV.WilsonCharge.generator from UV.WilsonChargePhase
open scoped ComplexConjugate
abbrev Lengths := Fin 4 → HopLength
abbrev Field := IntervalSlot → PhotonSample → ℝ
abbrev Slot := FourierSpinSlot

def lengths (g : WilsonGeometry) (j : Fin 4) := (g.2 j : ℝ)
structure Vertex where
  outMode : TorusMode
  inMode : TorusMode
  axis : Fin 4
  dir : Bool
  order : ℕ
  pos : 0 < order

def Vertex.shift (v : Vertex) (g : WilsonGeometry) :=
  if v.dir then lengths g v.axis else -lengths g v.axis

def Vertex.read (v : Vertex) (Z : Field) (y : PreparedSample) :=
  sampleHop v.outMode v.inMode v.axis (v.shift y.1) (fun x =>
    phaseMark v.order 0 (preparedInterval Z y v.axis v.dir x))

open private UV.WilsonCharge.hop_parameter from UV.WilsonChargeMeasured
theorem Vertex.measurable (v : Vertex) {Z : Field} (hZ : Measurable (Function.uncurry Z)) :
    Measurable (v.read Z) := by
  have hm : Measurable (fun y : PreparedSample => v.shift y.1) := by
    unfold shift lengths
    split <;> fun_prop
  apply UV.WilsonCharge.hop_parameter _ _ _ hm
  exact (show Continuous (phaseMark v.order 0) by unfold phaseMark UV.WilsonCharge.generator; fun_prop).measurable.comp
    (prepared_interval_measurable hZ v.axis v.dir)

def Bounded (w : WilsonGeometry → ℂ) :=
  Measurable w ∧ ∃ C : ℝ, ∀ g, ‖w g‖ ≤ C

theorem Bounded.const (c : ℂ) : Bounded (fun _ => c) := ⟨measurable_const,‖c‖,fun _ => le_rfl⟩

theorem Bounded.mul {u v : WilsonGeometry→ℂ} (a : Bounded u) (b : Bounded v) :
    Bounded (fun g => u g*v g) := by
  obtain ⟨mu,C,hC⟩ := a
  obtain ⟨mv,D,hD⟩ := b
  refine ⟨mu.mul mv,C*D,fun g => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC g) (hD g) (norm_nonneg _) ((norm_nonneg _).trans (hC g))

/-- One resolved spin and orientation choice, with separate vertex positions. -/
structure Row where
  V : Type
  [fV : Fintype V]
  weight : WilsonGeometry → ℂ
  vertex : V → Vertex

attribute [instance] Row.fV
def Row.read (r : Row) (Z : Field) (y : PreparedSample) :=
  r.weight y.1 * ∏ i,(r.vertex i).read Z y

def Row.join (r s : Row) : Row :=
  { V := r.V ⊕ s.V, weight := fun g => r.weight g*s.weight g, vertex := Sum.elim r.vertex s.vertex }

theorem Row.join_read (r s : Row) (Z : Field) (y : PreparedSample) :
    (r.join s).read Z y = r.read Z y * s.read Z y := by
  simp only [Row.read,Row.join,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  ring

structure Poly where
  choices : Type
  [fC : Fintype choices]
  row : choices → Row
attribute [instance] Poly.fC

namespace Poly

def read (P : Poly) (Z : Field) (y : PreparedSample) := ∑ c,(P.row c).read Z y
def regular (P : Poly) := ∀ c, Bounded (P.row c).weight

theorem measurable {P : Poly} (hp : P.regular) {Z : Field} (hZ : Measurable (Function.uncurry Z)) :
    Measurable (P.read Z) :=
  Finset.measurable_sum _ fun i _ => ((hp i).1.comp measurable_fst).mul
    (Finset.measurable_prod _ fun j _ => Vertex.measurable ((P.row i).vertex j) hZ)

def coeff (w : WilsonGeometry → ℂ) : Poly :=
  { choices := Unit, row := fun _ => { V := Empty, vertex := Empty.elim, weight := w } }

def constant (c : ℂ) := coeff (fun _ => c)

def mul (P Q : Poly) : Poly :=
  { choices := P.choices × Q.choices, row := fun i => (P.row i.1).join (Q.row i.2) }

theorem coeff_read (w : WilsonGeometry→ℂ) (Z : Field) (y : PreparedSample) :
    (coeff w).read Z y = w y.1 := by simp [read,Row.read,coeff]

theorem constant_read (c : ℂ) (Z : Field) (y : PreparedSample) :
    (constant c).read Z y = c := coeff_read _ _ _

theorem mul_read (P Q : Poly) (Z : Field) (y : PreparedSample) :
    (P.mul Q).read Z y = P.read Z y * Q.read Z y := by
  simp only [mul,read,Fintype.sum_prod_type,Row.join_read,sum_mul,mul_sum]
  exact sum_comm

theorem regular.mul {P Q : Poly} (a : P.regular) (b : Q.regular) : (P.mul Q).regular :=
  fun i => (a i.1).mul (b i.2)
theorem regular.const (c : ℂ) : (constant c).regular := fun _ => Bounded.const _
theorem regular.coeff {w : WilsonGeometry→ℂ} (hw : Bounded w) : (Poly.coeff w).regular := fun _ => hw

def product {I : Type} [Fintype I] (p : I→Poly) : Poly :=
  { choices := (i : I) → (p i).choices, row := fun c =>
      { V := (i : I) × ((p i).row (c i)).V, weight := fun g => ∏ i, ((p i).row (c i)).weight g,
        vertex := fun j => ((p j.1).row (c j.1)).vertex j.2 } }

theorem product_read {I : Type} [Fintype I] (p : I→Poly) (Z : Field) (y : PreparedSample) :
    (product p).read Z y = ∏ i,(p i).read Z y := by
  classical
  simp only [read,Row.read,product,Fintype.prod_sum,Fintype.prod_sigma,prod_mul_distrib]

theorem regular.product {I : Type} [Fintype I] {p : I→Poly} (hp : ∀ i,(p i).regular) :
    (Poly.product p).regular := by
  intro c
  let w (i : I) := ((p i).row (c i)).weight
  have h (s : Finset I) : Bounded (fun g => ∏ i∈s,w i g) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using Bounded.const 1
    | @insert i s hi ih => simpa only [prod_insert hi] using (hp i (c i)).mul ih
  exact h univ

end Poly
end UV.WilsonCharge.Bare
