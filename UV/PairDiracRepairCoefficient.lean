import UV.PairDiracRepairTerm

/-! Finite sums of joint integrands, possibly on different spaces for different contractions. Multiplication is the Cartesian product of lists. All summands have absolute integrals separately. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev Coeff := List Term
namespace Coeff

def Good (u : Coeff) := ∀ t ∈ u, Term.good t
def sum (u : Coeff) := (u.map Term.value).sum
def weight (u : Coeff) := (u.map Term.mass).sum
def times (u v : Coeff) := u.flatMap (fun a => v.map (Term.mul a))
def scale (c : ℂ) (u : Coeff) := u.map (Term.scale c)

variable {u v : Coeff}

theorem singleton {a : Term} (h : a.good) : Good [a] := by
  simpa [Good] using h

theorem append (h : Good u) (k : Good v) : Good (u++v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (k a)

theorem good_times (h : Good u) (k : Good v) : Good (times u v) := by
  intro c hc
  obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  exact Term.good_mul (h _ ha) (k _ hb)

theorem good_scale (c : ℂ) (h : Good u) : Good (scale c u) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Term.good_scale (h _ hb) _

theorem sum_cons (x : Term) (u : Coeff) : sum (x::u) = x.value+sum u := by
  rw [sum,List.map_cons,List.sum_cons]; rfl

theorem sum_append (u v : Coeff) : sum (u++v) = sum u + sum v := by
  rw [sum,List.map_append,List.sum_append]; rfl

theorem sum_scale (c : ℂ) (u : Coeff) : sum (scale c u) = c*sum u := by
  induction u with
  | nil => simp [sum,scale]
  | cons x u ih =>
    change sum ((x.scale c)::scale c u) = c*sum (x::u)
    rw [sum_cons,sum_cons,Term.value_scale,ih,mul_add]

theorem sum_row (t : Term) (v : Coeff) :
    sum (v.map (Term.mul t)) = t.value*sum v := by
  induction v with
  | nil => simp [sum]
  | cons x v ih =>
    rw [List.map_cons,sum_cons,sum_cons,Term.value_mul,ih,mul_add]

theorem sum_times (u v : Coeff) : sum (times u v) = sum u*sum v := by
  induction u with
  | nil => simp [sum,times]
  | cons x u ih =>
    change sum (v.map (Term.mul x) ++ times u v) = sum (x::u)*sum v
    rw [sum_append,sum_cons,sum_row,ih,add_mul]

theorem abs_sum (u : Coeff) : ‖sum u‖ ≤ weight u := by
  induction u with
  | nil => simp [sum,weight]
  | cons x u ih =>
    rw [sum_cons,weight,List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _) ih)

end Coeff

end UV.FixedShell
