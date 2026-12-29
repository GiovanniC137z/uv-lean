import UV.OpticalEndpointFormFlat

/-! All channels have the same radial lower bound. Outside one distinguished channel the strictly positive occupation price supplies the additional gap. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
variable {I:Type} [DecidableEq I]


variable (d:Chart) (j:ℤ) (e:I→ℝ)

theorem split_norm (x:C (FiniteVec I)) (s:Finset I) (p:∀ r,(x.val r).support⊆s):
    ‖joint d I x‖^2=∑ i∈s,‖read d i x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  nth_rw 1 [resolve_test x s p]
  rw [map_sum,sum_inner,RCLike.re_eq_complex_re,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [slot_inner,norm_sq_eq_re_inner (𝕜:=ℂ)];rfl

theorem single_le (x:C (FiniteVec I)) (i:I):‖read d i x‖^2≤‖joint d I x‖^2:=by
  obtain ⟨s,h⟩:=occupied_set x
  rw [split_norm d x (insert i s) (fun r=>(h r).trans (Finset.subset_insert ..))]
  exact Finset.single_le_sum (f:=fun i=>‖read d i x‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_insert_self ..)

theorem flat_bound (u:∀ i,0≤e i) (i:I) {m:ℝ} (l:∀ k,k≠i→m≤e k) (x:C (FiniteVec I)):
    (β d j+m)*‖joint d I x‖^2≤(flat d j e x x).re+m*‖read d i x‖^2:=by
  obtain ⟨s,h⟩:=occupied_set x
  let S:=insert i s
  have r:∀ t,(x.val t).support⊆S:=fun t=>(h t).trans (Finset.subset_insert ..)
  have z: (∑ k∈S,if k=i then m*‖read d k x‖^2 else 0)=m*‖read d i x‖^2:=by simp [S]
  rw [split_norm d x S r,flat_bill d j e u x S r,←z,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have b:β d j*‖read d k x‖^2≤(bare d j (piece k x) (piece k x)).re:=
    (reference d j).2.lower _
  rw [add_mul,add_assoc]
  refine add_le_add b ?_
  split
  · exact le_add_of_nonneg_left (mul_nonneg (u _) (sq_nonneg _))
  rw [add_zero]
  exact mul_le_mul_of_nonneg_right (l _ (by assumption)) (sq_nonneg _)

theorem projected_price (u:∀ i,0≤e i) (x:C (FiniteVec I)) (i:I):
    (d.kinetic scalar (piece i x) (piece i x)).re≤(flat d j e x x).re:=by
  obtain ⟨s,h⟩:=occupied_set x
  rw [flat_bill d j e u x (insert i s) (fun r=>(h r).trans (Finset.subset_insert ..))]
  refine le_trans ?_ (Finset.single_le_sum (f:=fun k=>
    (bare d j (piece k x) (piece k x)).re+e k*‖read d k x‖^2)
    (fun k _=>add_nonneg ((bare_p d j).nn _) (mul_nonneg (u k) (sq_nonneg _))) (Finset.mem_insert_self ..))
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (u _) (sq_nonneg _)))
  have a:=ang_reg d j scalar
  rw [bare,Chart.diagonal,Complex.add_re,d.potential_re a.fibre]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae
    (radial_ae.mono fun _ hr=>mul_nonneg (d.pos hr).le (a.2.2.2 _ hr _)))

end Lowest

end UV.WilsonForm
