import UV.PhotonLimitSpaceRotate

/-! The pullback of a spatial translation rotates both the vector signals and the scalar white signal. The action is independent of the time basis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}

variable (K:Mode→ℂ) (d:Panel) (u:Sample) (i:d.1)
theorem component_sum {I:Type} [Fintype I] (a:ℂ) (x:Bool→I→ℝ) (w:I→ℝ) (b:Bool):
    (∑ j,component a (fun r=>x r j) b*w j)=
      component a (fun r=>∑ j,x r j*w j) b:=by
  cases b <;> simp only [component,Bool.false_eq_true,if_false,if_true,add_mul,
    sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

theorem potential_move (t:ℝ) (b:Bool):
    potential (cut d (rotate K u)) i (scalar b) t=
    component (K i) (fun r=>potential (cut d u) i (scalar r) t) b:=
  component_sum (K i) (fun r (j:d.2)=>u (i,(r,none),j)) (fun j=>sound j t) b

theorem response_move (t:ℝ) (b:Bool) (l:Fin 3):
    response (freq_pos hr i) (signal (cut d (rotate K u)) i (ray (b,l))) t=
    component (K i) (fun r=>response (freq_pos hr i)
      (signal (cut d u) i (ray (r,l))) t) b:=by
  simp only [response,signal,sum_inner,real_inner_smul_left]
  exact component_sum (K i) (fun r (j:d.2)=>u (i,(r,some l),j))
    (fun j=>⟪clockBasis j,source (freq_pos hr i) t⟫) b

theorem part_rotate (z h:ℂ) (f:Bool→ℝ):
    (∑ b,component (conj h) f b*part b z)=(∑ b,f b*part b (z*h)):=by
  simp [component,part]
  ring

end Space
end UV.PhotonLimit
