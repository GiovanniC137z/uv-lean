import UV.ZeroKuboVacMaxwell

/-! Ordinary test fields on the physical cell. Compute their normalized real Fourier coefficients with the actual projected unit axes. On a transverse coefficient the projection acts identically. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev FieldTest := ℝ → Spatial → Spatial

def transform (R : ℝ) (F : FieldTest) (k : Mode) (r : Bool) (t : ℝ) :=
  unitMass R • ∫ x,part r (harmonic R k x) • F t x ∂box R
def spectrum (R : ℝ) (F : FieldTest) : Test :=
  fun k d t => ⟪polarization R k d.2,transform R F k d.1 t⟫
def transverse (R : ℝ) (F : FieldTest) :=
  ∀ k r t,⟪p R k,transform R F k r t⟫=0

variable {R : ℝ} {F : FieldTest} (hc : ∀ t,Continuous (F t))

theorem transverse_component (h : transverse R F) (k : Mode) (d : Ray) (t : ℝ) :
    spectrum R F k d t=transform R F k d.1 t d.2 := by
  let S := (ℝ ∙ p R k)ᗮ
  have hm : transform R F k d.1 t ∈ S :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h ..)
  have he := S.starProjection_inner_eq_zero (axis d.2).val _ hm
  rw [inner_sub_left,sub_eq_zero] at he
  change ⟪S.starProjection (axis d.2).val,transform R F k d.1 t⟫=_
  rw [←he]
  simp [axis,EuclideanSpace.inner_single_left]

theorem raw_beam (R : ℝ) (k : Mode) (l : Fin 3) (x : Spatial) :
    beam R 0 k l x=⟪polarization R k l,x⟫ := by
  simp [beam,gain]

include hc
theorem spatial_integral (R : ℝ) (k : Mode) (d : Ray) (t : ℝ) :
    spectrum R F k d t =
      unitMass R * ∫ x,part d.1 (harmonic R k x) * beam R 0 k d.2 (F t x) ∂box R := by
  have hi := box_int R (((part d.1).continuous.comp (harmonic_cont R k)).smul (hc t))
  have h := (innerSL ℝ (polarization R k d.2)).integral_comp_comm hi
  simp only [innerSL_apply,real_inner_smul_right] at h
  simp only [spectrum,transform,raw_beam,real_inner_smul_right]
  exact congrArg (unitMass R * ·) h.symm

variable {s : Finset Mode} {n : Finset Tone} (hr : 0<R) (Y : Coords s n)

theorem channel_integral (d : Ray) (t : ℝ) :
    (∫ x,vectorLine hr 0 Y d (t,x) (F t x) ∂box R)=
      ∑ i : s, spectrum R F i d t * response (freq_pos hr i) (signal Y i (ray d)) t := by
  simp only [vectorLine,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    smul_eq_mul,integral_const_mul]
  rw [integral_finset_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [spatial_integral hc]
    simp_rw [mul_assoc]
    rw [integral_const_mul];ring
  intro i _
  exact box_int R ((continuous_const.mul
    ((part _).continuous.comp (harmonic_cont ..))).mul ((beam ..).continuous.comp (hc t)))

theorem spatial_read (t : ℝ) :
    (∫ x,A hr 0 Y (t,x) (F t x) ∂box R)=
      ∑ i : s, ∑ d,spectrum R F i d t * response (freq_pos hr i) (signal Y i (ray d)) t := by
  simp only [A,ContinuousLinearMap.sum_apply]
  rw [integral_finset_sum]
  · simp_rw [channel_integral hc]
    exact Finset.sum_comm
  intro d _
  exact box_int R (((vector_cont hr 0 Y d).comp
    (continuous_const.prodMk continuous_id)).clm_apply (hc t))

end UV.SlabPhoton.Vacuum
