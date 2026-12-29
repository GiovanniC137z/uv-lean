import UV.TransverseBasisChoice
import UV.TransverseBasisCross

/-! Complete any measurable transverse pair, retaining both vectors pointwise. The auxiliary axis is fixed by momentum only away from zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SliceFrame

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.PauliFierz UV.Conversion
local notation "S" => Spatial

variable (R:Polarization)

def axis (k:S):S := if k=0 then curl (R.vec 0 0) (R.vec 0 1) else ‖k‖⁻¹ • k

theorem axis_unit (k:S) : ‖axis R k‖=1:=by
  unfold axis
  split
  · exact curl_unit (R.unit _ _) (R.unit _ _) (R.independent _)
  · exact normalized ‹_›

theorem axis_m : Measurable (axis R):=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

theorem axis_transverse (k:S) (i:Fin 2) : inner ℝ (axis R k) (R.vec k i)=0:=by
  unfold axis
  split
  · subst k
    rw [real_inner_comm]
    fin_cases i
    · exact curl_left ..
    · exact curl_right ..
  · rw [real_inner_smul_left,R.transverse,mul_zero]

def triad (k:S):Fin 3→Spatial:=Fin.cons (α:=fun _=>Spatial) (axis R k) (R.vec k)

theorem triad_m (i:Fin 3) : Measurable (fun k=>triad R k i):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact axis_m R
  · exact (measurable_pi_apply j).comp R.m

theorem triad_on (k:S):Orthonormal ℝ (triad R k):=by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact axis_unit R k
    · exact R.unit k j
  · intro i j h
    have a:=axis_transverse R k 0
    have b:=axis_transverse R k 1
    have c:=R.independent k
    have d:= (real_inner_comm _ _).trans a
    have f:= (real_inner_comm _ _).trans b
    have g:= (real_inner_comm _ _).trans c
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact a | exact b | exact c | exact d | exact f | exact g

def complete (k:S) : OrthonormalBasis (Fin 3) ℝ Spatial :=
  OrthonormalBasis.mk (triad_on R k)
    ((triad_on R k).linearIndependent.span_eq_top_of_card_eq_finrank
      finrank_euclideanSpace.symm).ge

theorem complete_eq (k:S) : ⇑(complete R k)=triad R k:=OrthonormalBasis.coe_mk ..

def frame : Frame where
  basis:=complete R
  m i:=by simp only [complete_eq];exact triad_m R i
  axis k h:=by rw [complete_eq];exact if_neg h

theorem keeps_pair (p:S) (i:Fin 2) : ((frame R).ε (p,i)).val=R.vec p i:=by
  change complete R p i.succ=_
  rw [complete_eq]
  rfl

theorem projector {p:S} (h:p≠0) (i j:Fin 3) :
    (∑ l:Fin 2,R.vec p l i*R.vec p l j)=
      (if i=j then 1 else 0)-p i*p j/‖p‖^2:=by
  simpa only [keeps_pair] using (frame R).completeness h i j


end UV.SliceFrame
