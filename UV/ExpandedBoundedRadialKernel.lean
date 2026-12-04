import UV.ContinueCollarGreenOperator
import UV.ContinueCollarHilbertSchmidtCompact

/-! Bounded measurable radial kernels give actual Hilbert--Schmidt
integral operators. This generic construction is used below for the
literal neutral Green kernel; no operator is supplied as a premise. -/

noncomputable section
open MeasureTheory Set Real
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace

namespace UV.ExpandedBoundedRadialKernel

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

variable (K : ℝ → ℝ → ℝ) (M : ℝ)
  (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
  (hBound : ∀ r s, ‖K r s‖ ≤ M)

private def radialOne : RealRadialL2 := (memLp_const (μ := radialMeasure) (p := 2) (1:ℝ)).toLp _

private theorem radialOne_coe : ∀ᵐ r ∂radialMeasure,radialOne r=1 := MemLp.coeFn_toLp _

include hK hBound in
private theorem kernelRowMem (r : ℝ) : MemLp (K r) 2 radialMeasure :=
  MemLp.of_bound ((hK).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
    (Filter.Eventually.of_forall (hBound r))

def kernelRow (r : ℝ) : RealRadialL2 := (kernelRowMem K M hK hBound r).toLp _

theorem kernelRow_coe (r : ℝ) :
    ∀ᵐ s ∂radialMeasure,kernelRow K M hK hBound r s=K r s := (kernelRowMem K M hK hBound r).coeFn_toLp

private theorem kernelRow_bound (r : ℝ) :
    ‖kernelRow K M hK hBound r‖ ≤ M*‖radialOne‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [kernelRow_coe K M hK hBound r,radialOne_coe] with s hs h1
  simpa [hs,h1] using hBound r s

theorem kernelRow_uniform : ∃ B : ℝ,0 ≤ B ∧ ∀ r,‖kernelRow K M hK hBound r‖ ≤ B :=
  ⟨_,mul_nonneg ((norm_nonneg (K 0 0)).trans (hBound 0 0)) (norm_nonneg _),kernelRow_bound K M hK hBound⟩

theorem kernelRow_pair (r : ℝ) (f : RealRadialL2) :
    ⟪kernelRow K M hK hBound r,f⟫_ℝ = ∫ s,K r s*f s ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelRow_coe K M hK hBound r] with s hs
  simp [hs,mul_comm]

private theorem integralKernelMem (f : RealRadialL2) :
    MemLp (fun r => ⟪kernelRow K M hK hBound r,f⟫_ℝ) 2 radialMeasure := by
  refine MemLp.of_bound ?_ (M*‖radialOne‖*‖f‖) ?_
  · simp_rw [kernelRow_pair]
    exact ((hK).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := radialMeasure) |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun r => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (kernelRow_bound K M hK hBound r) (norm_nonneg _)))

private def kernelLinear : RealRadialL2 →ₗ[ℝ] RealRadialL2 where
  toFun f := (integralKernelMem K M hK hBound f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(integralKernelMem K M hK hBound (f+g)).coeFn_toLp,Lp.coeFn_add ((integralKernelMem K M hK hBound f).toLp _) ((integralKernelMem K M hK hBound g).toLp _),
      (integralKernelMem K M hK hBound f).coeFn_toLp,(integralKernelMem K M hK hBound g).coeFn_toLp] with r hr ha hf hg
    rw [hr,ha,Pi.add_apply,hf,hg,inner_add_right]
  map_smul' k f := by
    apply Lp.ext
    filter_upwards [(integralKernelMem K M hK hBound (k • f)).coeFn_toLp,Lp.coeFn_smul k ((integralKernelMem K M hK hBound f).toLp _),(integralKernelMem K M hK hBound f).coeFn_toLp] with r hr ha hf
    rw [RingHom.id_apply,hr,ha,Pi.smul_apply,hf,real_inner_smul_right,smul_eq_mul]

def kernelOperator : RealRadialL2 →L[ℝ] RealRadialL2 :=
  (kernelLinear K M hK hBound).mkContinuous (M*‖radialOne‖^2) (fun f => by
    have hb : ‖kernelLinear K M hK hBound f‖ ≤ (M*‖radialOne‖*‖f‖)*‖radialOne‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(integralKernelMem K M hK hBound f).coeFn_toLp,radialOne_coe] with r hr h1
      change ‖((integralKernelMem K M hK hBound f).toLp _) r‖ ≤ _
      rw [hr,h1,norm_one,mul_one]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (kernelRow_bound K M hK hBound r) (norm_nonneg _))
    convert hb using 1; ring)

theorem kernelOperator_coe (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure,kernelOperator K M hK hBound f r=∫ s,K r s*f s ∂radialMeasure :=
  (integralKernelMem K M hK hBound f).coeFn_toLp.mono fun r hr => hr.trans (kernelRow_pair K M hK hBound r f)

include hK hBound in
private theorem kernel_pair_integrable (f g : RealRadialL2) :
    Integrable (fun p : ℝ × ℝ => g p.1*(K p.1 p.2*f p.2)) (radialMeasure.prod radialMeasure) := by
  have hf : Integrable (fun x => ‖f x‖) radialMeasure := ((Lp.memLp f).integrable (by norm_num)).norm
  have hg : Integrable (fun x => ‖g x‖) radialMeasure := ((Lp.memLp g).integrable (by norm_num)).norm
  apply ((hg.mul_prod hf).const_mul (M)).mono'
  · exact (((Lp.stronglyMeasurable g).measurable.comp measurable_fst).mul
      ((hK).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd))).aestronglyMeasurable
  · filter_upwards with p
    rw [norm_mul,norm_mul]
    change _ ≤ M*(‖g p.1‖*‖f p.2‖)
    calc
      _ ≤ ‖g p.1‖*(M*‖f p.2‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hBound _ _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

theorem kernelOperator_symmetric (hSym : ∀ r s, K r s = K s r) : (kernelOperator K M hK hBound).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪kernelOperator K M hK hBound f,g⟫_ℝ = ⟪f,kernelOperator K M hK hBound g⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ r,∫ s,g r*(K r s*f s) ∂radialMeasure ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [kernelOperator_coe K M hK hBound f] with r hr
      rw [integral_const_mul]
      change g r*kernelOperator K M hK hBound f r=_
      rw [hr]
    _ = ∫ s,∫ r,g r*(K r s*f s) ∂radialMeasure ∂radialMeasure :=
      integral_integral_swap (kernel_pair_integrable K M hK hBound f g)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [kernelOperator_coe K M hK hBound g] with s hs
      change _ = kernelOperator K M hK hBound g s*f s
      rw [hs,←integral_mul_const]
      apply integral_congr_ae
      filter_upwards with r
      rw [hSym s r]
      ring

theorem kernelOperator_square_columns {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2)
 : Summable (fun i => ‖kernelOperator K M hK hBound (b i)‖^2) := by
  obtain ⟨B,hB,hbound⟩ := kernelRow_uniform K M hK hBound
  let g (i : ι) := kernelOperator K M hK hBound (b i)
  have hnorm (i : ι) : ‖g i‖^2=∫ r,‖g i r‖^2 ∂radialMeasure := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  apply summable_of_sum_le (c := ∫ _ : ℝ,B^2 ∂radialMeasure) (fun _ => sq_nonneg _)
  intro s
  simp_rw [show ∀ i,‖kernelOperator K M hK hBound (b i)‖^2 = ∫ r,‖g i r‖^2 ∂radialMeasure from hnorm]
  rw [← integral_finset_sum _ (fun i _ => (Lp.memLp (g i)).integrable_norm_pow (p := 2) (by norm_num))]
  apply integral_mono_ae (integrable_finset_sum s fun i _ => (Lp.memLp (g i)).integrable_norm_pow (p := 2) (by norm_num)) (integrable_const _)
  have hform : ∀ᵐ r ∂radialMeasure,∀ i ∈ s,g i r=⟪b i,kernelRow K M hK hBound r⟫_ℝ := by
    apply (Filter.eventually_all_finset s).mpr
    intro i _
    filter_upwards [kernelOperator_coe K M hK hBound (b i)] with r hr
    exact hr.trans ((kernelRow_pair K M hK hBound r (b i)).symm.trans (real_inner_comm _ _))
  filter_upwards [hform] with r hr
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z : ℝ => ‖z‖^2) (hr i hi))]
  exact (b.orthonormal.sum_inner_products_le (s := s) (kernelRow K M hK hBound r)).trans (pow_le_pow_left₀ (norm_nonneg _) (hbound r) 2)

theorem kernelOperator_compact : IsCompactOperator (kernelOperator K M hK hBound) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℝ RealRadialL2
  exact compact_of_square_columns b _ (kernelOperator_square_columns K M hK hBound b)


end UV.ExpandedBoundedRadialKernel
