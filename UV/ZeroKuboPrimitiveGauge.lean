import UV.ZeroKuboAngular

/-! Spatial residual of the periodic primitive with component periods 2πR. The price is proportional to the true distance from the anchor and the lifted link length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {R : ℝ} (hr : 0<R)
def arm (R : ℝ) (x : V) : V := WithLp.toLp 2 (fun j => R*sin (x j/R))
def miss (R : ℝ) (x z : V) := z-(arm R (x+z)-arm R x)

include hr
theorem arm_period (w : Net (frame hr)) (x : V) : arm R ((w:V)+x)=arm R x := by
  ext j
  obtain ⟨n,hn⟩ := grid hr w j
  change R*sin (((w:V)+x) j/R)=R*sin (x j/R)
  rw [PiLp.add_apply,hn,
    show ((n:ℝ)*(2*π*R)+x j)/R=x j/R+n*(2*π) by field_simp;ring,
    sin_add_int_mul_two_pi]

theorem miss_norm (x z : V) : ‖miss R x z‖≤‖z‖*((‖x‖+‖z‖)/R) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h : ‖miss R x z j‖ ≤ ‖z j‖*((‖x j‖+‖z j‖)/R) :=
    component_price hr (x j) (z j)
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (PiLp.norm_apply_le x j) (PiLp.norm_apply_le z j)) hr.le) (norm_nonneg _))

end UV.SlabPhoton.Periodic
