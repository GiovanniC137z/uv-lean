import UV.OpticalEndpointConnected

/-! Formal division in e, y and λ without identifying the variables. The lower indices are precisely the proper componentwise subindices. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff
namespace Triple

abbrev Index := ℕ × ℕ × ℕ
def total (a : Index) := a.1+a.2.1+a.2.2

theorem total_lt {a b : Index} (h : a<b) : total a < total b := by
  rcases a with ⟨i,j,k⟩
  rcases b with ⟨r,s,t⟩
  have l:=h.le
  have n:=h.ne
  change i≤r ∧ j≤s ∧ k≤t at l
  simp only [ne_eq,Prod.mk.injEq] at n
  change i+j+k<r+s+t
  omega

theorem total_pos {a : Index} (h : a≠0) : 0<total a := by
  rcases a with ⟨i,j,k⟩
  change (i,j,k) ≠ ((0,0,0):Index) at h
  simp only [ne_eq,Prod.mk.injEq] at h
  change 0 < i+j+k
  omega

abbrev Less (a : Index) := ↥(Iio a)
def earlier (a : Index) := (Fintype.equivFin (Less a)).symm

def divide (c : ℂ) (A D : Index→Coeff) (a : Index) : Coeff :=
  FixedShell.Coeff.scale c⁻¹ (A a) ++
    (List.ofFn (fun i : Fin (Fintype.card (Less a))=>
      let j:=earlier a i
      times (FixedShell.Coeff.scale (-c⁻¹) (D (a-j.val))) (divide c A D j.val))).flatten
termination_by total a
decreasing_by exact total_lt (earlier a i).property

theorem divide_good {A D : Index→Coeff} (c : ℂ) (u : ∀ a,Good (A a))
    (v : ∀ a,Good (D a)) (a : Index) : Good (divide c A D a) := by
  induction a using (measure total).wf.induction with
  | h a ih =>
    rw [divide]
    refine append (good_scale _ (u _)) (flatten_good (fun q hq=>?_))
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hq
    exact good_times (good_scale _ (v _)) (ih _ (total_lt (earlier a i).property))

theorem divide_value {c : ℂ} (hc : c≠0) (A D : Index→Coeff) (a : Index) :
    c*sum (divide c A D a) + (∑ j : Less a,sum (D (a-j.val))*sum (divide c A D j.val)) =
      sum (A a) := by
  have h : sum (divide c A D a) = c⁻¹*sum (A a)+
      ∑ j : Less a,(-c⁻¹*sum (D (a-j.val)))*sum (divide c A D j.val) := by
    conv_lhs=>rw [divide,sum_append,flatten_sum,List.map_ofFn,Fin.sum_ofFn,sum_scale]
    congr 1
    refine Fintype.sum_equiv (earlier a) _ _ (fun i=>?_ )
    simp only [Function.comp_apply,sum_times,sum_scale]
  rw [h]
  simp only [neg_mul,mul_assoc,Finset.sum_neg_distrib,←Finset.mul_sum]
  rw [←sub_eq_add_neg,←mul_sub,mul_inv_cancel_left₀ hc,sub_add_cancel]

end Triple

end UV.OpticalMoment
