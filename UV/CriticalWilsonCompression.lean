import UV.CriticalWilsonMass

/-! Lower bound for the determinant deficit in terms of an arbitrary finite set of input columns. The set is used only in the estimate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]
open UV.HeatLinkDeterminant

def low (a:HSKernel I) (s:Finset I):=∑ j∈s,mass a j

omit [DecidableEq I] in
theorem low_cap (a:HSKernel I) (s:Finset I):low a s≤‖a‖^2:=
  ((mass_total a).summable.sum_le_tsum s (fun i _=>mass_nn a i)).trans_eq (mass_total a).tsum_eq

theorem compress (a:HSKernel I) (s:Finset I):
    low a s ^2 / (2*((s.card:ℝ)+low a s)) ≤ loss a :=by
  let w (j:I):ℝ:=if j∈s then 1 else 0
  have hw (j:I):w j∈Icc (0:ℝ) 1:=by unfold w;split <;> norm_num
  have hs:HasSum w (s.card:ℝ):=by
    simpa [w,Finset.sum_ite_mem] using (hasSum_sum_of_ne_finset_zero (s:=s) (f:=w) (fun j hj=>if_neg hj) : HasSum w (∑ i∈s,w i))
  have h:=compressed_deficit (mass a) w (mass_nn a) hw (mass_total a).summable hs
  have ht:(∑' j,w j*mass a j)=low a s:=by
    rw [tsum_eq_sum (s:=s) (fun j hj=>by simp [w,hj])]
    exact Finset.sum_congr rfl fun j hj=>by simp [w,hj]
  dsimp only at h
  rwa [ht] at h

omit [DecidableEq I] in
theorem cost_near (a b:HSKernel I) (s:Finset I):
    low a s≤2*low b s+2*‖a-b‖^2:=by
  have h (j:I):mass a j≤2*mass b j+2*mass (a-b) j:=by
    have k:=((col_sum b j).mul_left 2).add ((col_sum (a-b) j).mul_left 2)
    rw [mass,mass,mass,←tsum_mul_left,←tsum_mul_left,←Summable.tsum_add
      ((col_sum b j).mul_left 2) ((col_sum (a-b) j).mul_left 2)]
    apply (col_sum a j).tsum_le_tsum _ k
    intro i
    change ‖a (i,j)‖^2 ≤ 2*‖b (i,j)‖^2+2*‖a (i,j)-b (i,j)‖^2
    have v:=norm_le_norm_sub_add (a (i,j)) (b (i,j))
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) v 2, sq_nonneg (‖b (i,j)‖-‖a (i,j)-b (i,j)‖)]
  have g:=Finset.sum_le_sum (s:=s) (fun j _=>h j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at g
  exact g.trans (add_le_add le_rfl (by gcongr;exact low_cap ..))

theorem stable_compress (a b:HSKernel I) (s:Finset I) {T H:ℝ}
    (ht:0<T) (h:2*T+2≤low a s) (u:‖a-b‖≤1) (v:‖b‖^2≤H):
    T^2/(2*((s.card:ℝ)+H)) ≤ loss b:=by
  have x:T≤low b s:=by nlinarith only [cost_near a b s,h,pow_le_pow_left₀ (norm_nonneg _) u 2]
  have y:low b s≤H:=(low_cap b s).trans v
  apply le_trans _ (compress b s)
  have hb:=ht.trans_le x
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ht.le x 2) (by positivity) (by gcongr)


end UV.CriticalWilson
