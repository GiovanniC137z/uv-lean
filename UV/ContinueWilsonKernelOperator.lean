import UV.ContinueTwoBandFourierKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! Integral operators with square-integrable kernels. A row only needs
to be square integrable almost everywhere. This permits unbounded
charged multiplier insertions in the Wilson torus. -/

noncomputable section
open MeasureTheory Real Filter
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
namespace UV.SectorPlane.WilsonKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

structure SquareKernel (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  val : X → X → ℂ
  measurable : Measurable (fun p : X × X => val p.1 p.2)
  square : Integrable (fun p : X × X => ‖val p.1 p.2‖^2) (μ.prod μ)

variable (K : SquareKernel X μ)

theorem l2_norm_square (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  have h := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) v v)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)] at h
  simpa only [←norm_sq_eq_re_inner] using h

theorem l2_norm_square_lintegral (v : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖v‖^2) = ∫⁻ x, ENNReal.ofReal (‖v x‖^2) ∂μ := by
  rw [l2_norm_square]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)) (ae_of_all _ fun _ => sq_nonneg _)

variable [IsFiniteMeasure μ]

def row (x : X) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp (fun y => conj (K.val x y)) 2 μ then h.toLp _ else 0

private theorem row_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, row μ K x y=conj (K.val x y) := by
  filter_upwards [K.square.prod_right_ae] with x hx
  have h : MemLp (fun y => conj (K.val x y)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_conj.measurable.comp (K.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)).mpr
    simpa using hx
  rw [row,dif_pos h]
  exact h.coeFn_toLp

private theorem row_norm : ∀ᵐ x ∂μ, ‖row μ K x‖^2 = ∫ y, ‖K.val x y‖^2 ∂μ := by
  filter_upwards [row_ae μ K] with x hx
  rw [l2_norm_square]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  simp only [hy,RCLike.norm_conj]

private theorem row_pair (v : Lp ℂ 2 μ) :
    (fun x => ⟪row μ K x,v⟫) =ᵐ[μ] fun x => ∫ y, K.val x y * v y ∂μ := by
  filter_upwards [row_ae μ K] with x hx
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  simp [hy,RCLike.inner_apply,mul_comm]

private theorem output_mem (v : Lp ℂ 2 μ) : MemLp (fun x => ⟪row μ K x,v⟫) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => ⟪row μ K x,v⟫) μ :=
    (K.measurable.mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable.congr (row_pair μ K v).symm
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (K.square.integral_prod_left.mul_const (‖v‖^2)).mono' (hm.norm.pow 2)
  filter_upwards [row_norm μ K] with x hx
  change ‖‖⟪row μ K x,v⟫‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _),←hx,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

def linear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun v := (output_mem μ K v).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(output_mem μ K (f+g)).coeFn_toLp,Lp.coeFn_add ((output_mem μ K f).toLp _) ((output_mem μ K g).toLp _),
      (output_mem μ K f).coeFn_toLp,(output_mem μ K g).coeFn_toLp] with x hx ha hf hg
    rw [hx,ha,Pi.add_apply,hf,hg,inner_add_right]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(output_mem μ K (c • f)).coeFn_toLp,Lp.coeFn_smul c ((output_mem μ K f).toLp _),
      (output_mem μ K f).coeFn_toLp] with x hx ha hf
    rw [RingHom.id_apply,hx,ha,Pi.smul_apply,hf,inner_smul_right,smul_eq_mul]

def squareMass : ℝ := ∫ p : X × X, ‖K.val p.1 p.2‖^2 ∂μ.prod μ

theorem output_square (v : Lp ℂ 2 μ) : ‖linear μ K v‖^2 ≤ squareMass μ K * ‖v‖^2 := by
  rw [l2_norm_square,squareMass,integral_prod _ K.square,←integral_mul_const]
  apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (p:=2) (by norm_num))
    (K.square.integral_prod_left.mul_const _)
  filter_upwards [(output_mem μ K v).coeFn_toLp,row_norm μ K] with x hx hrow
  change ‖((output_mem μ K v).toLp _) x‖^2 ≤ _
  rw [hx,←hrow,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

def operator : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (linear μ K).mkContinuous (√(squareMass μ K)) fun v => by
    have hs : 0≤squareMass μ K := integral_nonneg fun _ => sq_nonneg _
    have h := output_square μ K v
    rw [←Real.sq_sqrt hs,←mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))).mp h

theorem operator_coe (v : Lp ℂ 2 μ) :
    (fun x => operator μ K v x) =ᵐ[μ] fun x => ∫ y, K.val x y*v y ∂μ :=
  (output_mem μ K v).coeFn_toLp.trans (row_pair μ K v)

omit [IsFiniteMeasure μ] in
private theorem parseval {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (v : Lp ℂ 2 μ) :
    (∑' i, ENNReal.ofReal (‖⟪v,b i⟫‖^2)) = ENNReal.ofReal (‖v‖^2) := by
  have he (i : ι) : ‖⟪v,b i⟫‖ = ‖b.repr v i‖ := by rw [b.repr_apply_apply,norm_inner_symm]
  simp_rw [he]
  have hs : HasSum (fun i => ‖b.repr v i‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (show 0<(2:ℝ≥0∞).toReal by norm_num) (b.repr v)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable,hs.tsum_eq]

/-- The squared Hilbert–Schmidt norm in any countable Hilbert basis. -/
theorem operator_hilbert_schmidt {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    (∑' i, ENNReal.ofReal (‖operator μ K (b i)‖^2)) = ENNReal.ofReal (squareMass μ K) := by
  simp_rw [l2_norm_square_lintegral]
  rw [←lintegral_tsum (f:=fun i x => ENNReal.ofReal (‖operator μ K (b i) x‖^2)) (fun i => by fun_prop)]
  have hrows : ∀ᵐ x ∂μ, ∀ i, operator μ K (b i) x = ⟪row μ K x,b i⟫ :=
    ae_all_iff.mpr fun i => (output_mem μ K (b i)).coeFn_toLp
  rw [squareMass,integral_prod _ K.square,ofReal_integral_eq_lintegral_ofReal K.square.integral_prod_left
    (ae_of_all _ fun x => integral_nonneg fun y => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [hrows,row_norm μ K] with x hx hr
  simp_rw [hx]
  rw [parseval,hr]

end UV.SectorPlane.WilsonKernel
