import UV.ZeroKuboProduct

/-! A finite test of the untruncated Gaussian sample. Any injection of the observed real mode slots is allowed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I J : Type}

theorem coordinates [Fintype J] (e : J → I) (he : Function.Injective e) :
    MeasurePreserving (fun x : I → ℝ => fun j => x (e j)) (white I) (iid J) := by
  classical
  let s := Finset.univ.image e
  let f : J → s := fun j => ⟨e j,Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
  let b := Equiv.ofBijective f (show Function.Bijective f by
    refine ⟨fun j k h => he (congrArg Subtype.val h),?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,rfl⟩)
  exact (relabel_preserving b.symm).comp (restriction s)

def cylinder (s : Finset I) (u : I → ℝ) (x : I → ℝ) := ∑ i∈s,u i*x i
def cost (s : Finset I) (u : I → ℝ) := ∑ i∈s,u i^2

theorem cylinder_restrict (s : Finset I) (u x : I → ℝ) :
    cylinder s u x=pairing (s.restrict u) (s.restrict x) :=
  (Finset.sum_attach s (fun i => u i*x i)).symm

theorem power_restrict (s : Finset I) (u : I → ℝ) : power (s.restrict u)=cost s u :=
  Finset.sum_attach s (fun i => u i^2)

variable {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
include hx
theorem slot_lp (i : I) : MemLp (fun x => X x i) 2 μ := by
  have hi : MeasurePreserving (fun x => X x i) μ (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi (μ:=fun _ : I => gaussianReal 0 1) i).comp hx
  exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hi

theorem cylinder_lp (s : Finset I) (u : I → ℝ) : MemLp (fun x => cylinder s u (X x)) 2 μ := by
  unfold cylinder
  exact memLp_finset_sum _ (fun i _ => (slot_lp hx i).const_mul _)

theorem slot_mean (i : I) : (∫ x,X x i ∂μ)=0 := by
  have hi : MeasurePreserving (fun x => X x i) μ (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi (μ:=fun _ : I => gaussianReal 0 1) i).comp hx
  have h := integral_id_gaussianReal (μ:=0) (v:=1)
  rw [←hi.map_eq,integral_map hi.measurable.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at h
  exact h

variable [IsProbabilityMeasure μ]

theorem cylinder_centered (s : Finset I) (u : I → ℝ) : (∫ x,cylinder s u (X x) ∂μ)=0 := by
  unfold cylinder
  rw [integral_finset_sum _ (fun i _ => ((slot_lp hx i).integrable (by norm_num)).const_mul _)]
  simp [integral_const_mul,slot_mean hx]

theorem energy_cylinder (s : Finset I) (u : I → ℝ) :
    (∫ x,cylinder s u (X x)^2 ∂μ) = cost s u := by
  have hv := finite_comparison ((restriction s).comp hx) (V:=fun _ => 0)
    continuous_const ⟨0,fun _ => le_rfl⟩ (le_refl 0)
    (fun x h => by simp) (s.restrict u)
  have he (x : Ω) : pairing (s.restrict u) (s.restrict (X x))=cylinder s u (X x) :=
    (cylinder_restrict ..).symm
  simp only [Function.comp_apply,he,Between,power_restrict,variance,testMoment,
    Real.exp_zero,mul_one,pow_zero,pow_one,cylinder_centered hx,integral_const,
    measureReal_univ_eq_one,one_smul,div_one,zero_pow (by decide : 2 ≠ 0),sub_zero,
    add_zero] at hv
  exact le_antisymm (hv.2 zero_lt_one) hv.1

end UV.SlabPhoton
