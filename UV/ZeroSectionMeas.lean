import UV.ZeroSectionWords
import UV.ZeroProbeRate
import UV.ZeroSampleMask
import UV.ZeroSmoothSource

/-! Every finite determinant is measurable on the original Maxwell
space, including each of its derivatives. The rate constant for an
order is independent of both frequency cutoffs. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks
open UV.CellSpectrum UV.ChargeGrowth UV.WilsonCharge UV.BoundedHop UV.RelativeSoft
open UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology ContDiff
namespace UV.HeatLinkMaxwell

set_option maxHeartbeats 1500000

theorem one_kernel_measurable {Y A : Type} [MeasurableSpace Y] [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (K : Y → SlabKernel.Bounded A)
    (hK : Measurable (fun p : (Y × A) × A => (K p.1.1).val p.1.2 p.2))
    (v w : Lp ℂ 2 μ) :
    Measurable (fun y => inner ℂ v (SlabKernel.operator μ (K y) w)) := by
  let F := fun p : Y × A => ∫ t, (K p.1).val p.2 t*w t ∂μ
  have hF : Measurable F := (hK.mul ((Lp.stronglyMeasurable w).measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hE (y) : inner ℂ v (SlabKernel.operator μ (K y) w) =
      ∫ x, F (y,x) * conj (v x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [SlabKernel.operator_coe μ (K y) w] with x hw
    rw [RCLike.inner_apply,hw]
  simp_rw [hE]
  exact (hF.mul (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

abbrev maxwellFrame := ChordFrame.ofBasis periodBasis

variable {a : ℝ} (ha : 0 < a) (s m : ℝ) {n : ℕ} (v w : Fin n → SpinSpace periodBasis)
  (q : Finset WholeIndex)

theorem section_meas (t : ℝ) (i j : q) :
    Measurable (fun X => sectionMatrix maxwellFrame ha (fieldBound ha s X) q m t i j) := by
  have hk := spin_kernel_parameter (Y:=Sample) (A:=field s a) (e:=fun _ => t) periodBasis
    measurable_const (fun _ => ha) measurable_const (fixed_field_measurable s ha)
    (fun X => (field_smooth s ha X).continuous)
  have hr := one_kernel_measurable (spinVolume periodBasis)
    (fun X => fullKernel periodBasis ha t (fieldBound ha s X).ha) hk
    (spinBasis maxwellFrame 4 i.val) (spinBasis maxwellFrame 4 j.val)
  simp only [sectionMatrix,Matrix.add_apply,hsSection,fourierSection,table_read,inner_smul_right]
  exact measurable_const.add (measurable_const.mul hr)

def cutSource (X : Sample) := restoredCut (borderSet (Fin n) q) ∘
  jointTable maxwellFrame ha (fieldBound ha s X) v w m

theorem cut_meas (t : ℝ) : Measurable (fun X => cutSource ha s m v w q X t) := by
  classical
  let U := leftTest (spinBasis maxwellFrame 4) q v
  let V := rightTest (spinBasis maxwellFrame 4) q (fun i => (m:ℂ)⁻¹ • w i)
  let M := fun X => fromBlocks (sectionMatrix maxwellFrame ha (fieldBound ha s X) q m t) V (-U) 0
  have he (X) : cutSource ha s m v w q X t = (M X).det :=
    cut_determinant maxwellFrame ha (fieldBound ha s X) (field_periodic s a X) v w q m t
  have hr (i j) : Measurable (fun X => M X i j) := by
    cases i <;> cases j
    · exact section_meas ha s m q t _ _
    all_goals exact measurable_const
  simp only [he,Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (Finset.measurable_prod _ fun _ _ => hr _ _)

theorem cut_common_rate (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Finset WholeIndex) X t,
      ‖iteratedDeriv l (cutSource ha s m v w r X) t‖ ≤ C * fieldWeight a s X ^ (l*l) :=
  joint_rate maxwellFrame ha (fieldBound ha s) v w m (field_weight_one s a) l

theorem cut_jets : Jets (fieldWeight a s) (cutSource ha s m v w q) where
  smooth X := ((cut_regular _).restrict_scalars ℝ).comp
    (joint_table_smooth maxwellFrame ha (fieldBound ha s X) v w m)
  bound l := by
    obtain ⟨C,hc,h⟩ := cut_common_rate ha s m v w l
    exact ⟨C,hc,l*l,h q⟩

end UV.HeatLinkMaxwell