import UV.NextInclusiveAngle

/-! Hemisphere slice at K = n+2. The second variable v = √(1−x²)
removes the integrable endpoint singularity even in dimension K = 2. -/
noncomputable section
namespace UV.ShellTailTest
open Real MeasureTheory Filter Set
open scoped Topology

def slice (n : ℕ) (a x : ℝ) :=
  x * (1-x^2)^(((n:ℝ)-1)/2) * exp (-(a*x^2))

def radial (n : ℕ) (a v : ℝ) := v^n * exp (-(a*(1-v^2)))
def flip (v : ℝ) := √(1-v^2)

theorem flip_pos {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 < 1-v^2 :=
  sub_pos.mpr (by nlinarith [hv.1,hv.2])

theorem flip_map {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : flip v ∈ Ioo (0:ℝ) 1 := by
  rw [flip]
  refine ⟨sqrt_pos.mpr (flip_pos hv),?_⟩
  exact (Real.sqrt_lt' one_pos).mpr (by nlinarith [hv.1])

theorem twice {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : flip (flip v) = v := by
  rw [flip,flip,sq_sqrt (flip_pos hv).le,sub_sub_cancel,sqrt_sq hv.1.le]

set_option maxHeartbeats 420000 in
theorem sliced (n : ℕ) (a : ℝ) :
    IntegrableOn (slice n a) (Ioo (0:ℝ) 1) ∧
    (∫ x in Ioo (0:ℝ) 1,slice n a x) = ∫ v in Ioo (0:ℝ) 1,radial n a v := by
  let J := Ioo (0:ℝ) 1
  let d := fun v => -(2*v)/(2*flip v)
  have hm : flip '' J = J :=
    Subset.antisymm (image_subset_iff.mpr fun _ h => flip_map h)
      (fun v h => ⟨_,flip_map h,twice h⟩)
  have hi : InjOn flip J := by
    intro x hx y hy he
    rw [←twice hx,he,twice hy]
  have hd (v : ℝ) (hv : v ∈ J) : HasDerivWithinAt flip (d v) J v := by
    have hf := (((hasDerivAt_id' v).pow 2).const_sub 1).sqrt (flip_pos hv).ne'
    simpa [flip,d] using hf.hasDerivWithinAt (s := J)
  have he : ∀ᵐ v ∂volume.restrict J, |d v| • slice n a (flip v) = radial n a v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hp := hv.1
    have hq := (flip_map hv).1
    have hsq : flip v ^ 2 = 1-v^2 := sq_sqrt (flip_pos hv).le
    have hh : (v^2)^(((n:ℝ)-1)/2) = v^n/v := by
      rw [←Real.rpow_natCast_mul hp.le,show ((2:ℕ):ℝ)*(((n:ℝ)-1)/2) = n-1 by push_cast; ring,
        Real.rpow_sub hp,Real.rpow_natCast,Real.rpow_one]
    rw [smul_eq_mul,slice,hsq,sub_sub_cancel,hh,radial]
    dsimp [d]
    rw [abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    field_simp
  have hr : IntegrableOn (radial n a) J :=
    (Continuous.integrableOn_Icc (by unfold radial; fun_prop)).mono_set Ioo_subset_Icc_self
  refine ⟨?_,?_⟩
  · change IntegrableOn (slice n a) J volume
    rw [←hm,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi]
    exact Integrable.congr hr (he.mono fun _ e => e.symm)
  change (∫ x in J, slice n a x) = _
  rw [←hm,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
  exact integral_congr_ae he

end UV.ShellTailTest
