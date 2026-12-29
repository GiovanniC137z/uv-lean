import UV.HeatLinkCoverKernel

/-! Pointwise Cauchy–Schwarz with the absolute kernel as weight and the resulting integrated operator bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
namespace Kernel
variable (K : Kernel μ)

theorem row_cauchy (x : X) (f : Lp ℂ 2 μ) :
    ‖∫ y, K.val x y * f y ∂μ‖^2 ≤ (∫ y, ‖K.val x y‖ ∂μ) *
      ∫ y, ‖K.val x y‖*‖f y‖^2 ∂μ := by
  let H := fun y => ‖K.val x y‖
  let u := fun y => Real.sqrt (H y)
  let v := fun y => u y * ‖f y‖
  have hH : Measurable H := (K.measurable.comp (measurable_const.prodMk measurable_id)).norm
  have hu : Measurable u := hH.sqrt
  have hv : Measurable v := hu.mul (Lp.stronglyMeasurable f).measurable.norm
  have huSq (y : X) : (u y)^2 = H y := Real.sq_sqrt (norm_nonneg _)
  have hvSq (y : X) : (v y)^2 = H y*‖f y‖^2 := by unfold v; rw [mul_pow,huSq]
  have hu2 : MemLp u 2 μ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr (by
    simp only [huSq]; exact K.rows x)
  have vi : Integrable (fun y => H y*‖f y‖^2) μ :=
    ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)).bdd_mul' hH.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact K.bounded _ _)
  have hv2 : MemLp v 2 μ := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr (by
    simpa only [Real.norm_eq_abs,sq_abs,hvSq] using vi)
  have hpq : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (f := u) (g := v) hpq
    (ae_of_all μ (fun y => (Real.sqrt_nonneg _ : 0 ≤ u y)))
    (ae_of_all μ (fun y => (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _) : 0 ≤ v y)))
    (show MemLp u (ENNReal.ofReal (2:ℝ)) μ by simpa using hu2)
    (show MemLp v (ENNReal.ofReal (2:ℝ)) μ by simpa using hv2)
  have huv (y) : u y * v y = ‖K.val x y * f y‖ := by
    rw [norm_mul]
    change u y * (u y*‖f y‖) = H y * ‖f y‖
    rw [← huSq y]
    ring
  simp only [huv,Real.rpow_two,huSq,hvSq,← Real.sqrt_eq_rpow] at hcs
  have hpos : 0 ≤ ∫ y, H y ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  have hpos' : 0 ≤ ∫ y, H y * ‖f y‖^2 ∂μ := integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc
    _ ≤ (Real.sqrt (∫ y,H y ∂μ)*Real.sqrt (∫ y,H y*‖f y‖^2 ∂μ))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hcs) 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt hpos,Real.sq_sqrt hpos']

variable [SFinite μ]

theorem output_mem (v : Lp ℂ 2 μ) : MemLp (fun x => inner ℂ (K.row x) v) 2 μ := by
  have h : AEStronglyMeasurable (fun x => inner ℂ (K.row x) v) μ := by
    simp_rw [row_eval]
    exact (K.measurable.mul ((Lp.stronglyMeasurable v).measurable.comp
      measurable_snd)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm h).mpr
  apply ((K.bill_int v).integral_prod_left.const_mul K.mass).mono' (h.norm.pow 2)
  filter_upwards with x
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),row_eval]
  exact (K.row_cauchy x v).trans (mul_le_mul_of_nonneg_right (K.row_le x)
    (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))

def linear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun v := (K.output_mem v).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(K.output_mem (f+g)).coeFn_toLp,Lp.coeFn_add ((K.output_mem f).toLp _)
      ((K.output_mem g).toLp _),(K.output_mem f).coeFn_toLp,(K.output_mem g).coeFn_toLp] with x hx ha hf hg
    rw [hx,ha,Pi.add_apply,hf,hg,inner_add_right]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(K.output_mem (c • f)).coeFn_toLp,Lp.coeFn_smul c ((K.output_mem f).toLp _),
      (K.output_mem f).coeFn_toLp] with x hx ha hf
    rw [RingHom.id_apply,hx,ha,Pi.smul_apply,hf,inner_smul_right,smul_eq_mul]

theorem linear_bound (f : Lp ℂ 2 μ) : ‖K.linear f‖ ≤ K.mass * ‖f‖ := by
  have h := K.bill_int f
  have H : ‖K.linear f‖^2 ≤ K.mass*(K.mass*‖f‖^2) := by
    rw [WilsonKernel.l2_norm_square μ (K.linear f),WilsonKernel.l2_norm_square μ f]
    have hpt : ∀ᵐ x ∂μ, ‖K.linear f x‖^2 ≤ K.mass*(∫ y,K.bill f (x,y) ∂μ) := by
      filter_upwards [(K.output_mem f).coeFn_toLp] with x hx
      change ‖((K.output_mem f).toLp _) x‖^2 ≤ _
      rw [hx,row_eval]
      exact (K.row_cauchy x f).trans (mul_le_mul_of_nonneg_right (K.row_le x)
        (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))
    apply (integral_mono_ae ((Lp.memLp _).integrable_norm_pow (p:=2) (by norm_num))
      (h.integral_prod_left.const_mul _) hpt).trans
    rw [integral_const_mul,←integral_prod _ h,integral_prod_symm _ h,
      ←integral_const_mul K.mass (fun y => ‖f y‖^2)]
    apply mul_le_mul_of_nonneg_left _ K.mass_nn
    apply integral_mono h.integral_prod_right (((Lp.memLp f).integrable_norm_pow
      (p:=2) (by norm_num)).const_mul _)
    intro y
    simp only [bill,integral_mul_const]
    exact mul_le_mul_of_nonneg_right (K.col_le y) (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.mass_nn (norm_nonneg _))).mp
  rwa [mul_pow,pow_two K.mass,mul_assoc]

def op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := K.linear.mkContinuous K.mass K.linear_bound

theorem op_bound : ‖K.op‖ ≤ K.mass := K.op.opNorm_le_bound K.mass_nn K.linear_bound

theorem op_coe (v : Lp ℂ 2 μ) : (K.op v : X → ℂ) =ᵐ[μ] fun x => inner ℂ (K.row x) v :=
  (K.output_mem v).coeFn_toLp

theorem op_integral (v : Lp ℂ 2 μ) :
    (K.op v : X → ℂ) =ᵐ[μ] fun x => ∫ y,K.val x y*v y ∂μ := by
  simp_rw [←row_eval]; exact K.op_coe v

end Kernel

end UV.SlabPhoton.Cover
