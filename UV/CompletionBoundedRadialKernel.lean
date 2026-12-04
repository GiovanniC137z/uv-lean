import UV.ContinueCollarGreenOperator
import UV.ContinueCollarHilbertSchmidtCompact
import Lean.Util.CollectAxioms

/-! A bounded symmetric kernel on the actual radial L2 space.

This constructor takes a concrete measurable kernel and its pointwise
bound. The integral operator, its representative, symmetry and compactness
are proved here. It does not take an operator, a spectral representation,
or a compactness statement as input.
-/

noncomputable section
open MeasureTheory Set Real
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace

namespace UV.WeightedRadialKernel

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

structure BoundedKernel where
  value : ℝ → ℝ → ℝ
  measurable : Measurable (fun p : ℝ × ℝ => value p.1 p.2)
  symmetric : ∀ r s, value r s = value s r
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_le : ∀ r s, ‖value r s‖ ≤ bound

private def radialOne : RealRadialL2 :=
  (memLp_const (μ := radialMeasure) (p := 2) (1 : ℝ)).toLp _

private theorem radialOne_coe : ∀ᵐ r ∂radialMeasure, radialOne r = 1 :=
  MemLp.coeFn_toLp _

private theorem radialOne_norm : ‖radialOne‖ = 1 := by
  have hsq : ‖radialOne‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have he : (fun r : ℝ => ⟪radialOne r, radialOne r⟫_ℝ) =ᵐ[radialMeasure]
        fun _ => (1 : ℝ) := radialOne_coe.mono fun r hr => by simp [hr]
    rw [integral_congr_ae he]
    simp [radialMeasure]
  nlinarith only [hsq, norm_nonneg radialOne]

private theorem row_memLp (K : BoundedKernel) (r : ℝ) :
    MemLp (K.value r) 2 radialMeasure :=
  MemLp.of_bound (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    K.bound (Filter.Eventually.of_forall (K.norm_le r))

def row (K : BoundedKernel) (r : ℝ) : RealRadialL2 := (row_memLp K r).toLp _

theorem row_coe (K : BoundedKernel) (r : ℝ) :
    ∀ᵐ s ∂radialMeasure, row K r s = K.value r s := (row_memLp K r).coeFn_toLp

theorem row_bound (K : BoundedKernel) (r : ℝ) : ‖row K r‖ ≤ K.bound := by
  have h : ‖row K r‖ ≤ K.bound * ‖radialOne‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [row_coe K r, radialOne_coe] with s hs h1
    simpa [hs, h1] using K.norm_le r s
  simpa only [radialOne_norm, mul_one] using h

theorem row_pair (K : BoundedKernel) (r : ℝ) (f : RealRadialL2) :
    ⟪row K r, f⟫_ℝ = ∫ s, K.value r s * f s ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [row_coe K r] with s hs
  simp [hs, mul_comm]

private theorem response_memLp (K : BoundedKernel) (f : RealRadialL2) :
    MemLp (fun r => ⟪row K r, f⟫_ℝ) 2 radialMeasure := by
  refine MemLp.of_bound ?_ (K.bound * ‖f‖) ?_
  · simp_rw [row_pair]
    exact (K.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp
      measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := radialMeasure)
      |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun r =>
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (row_bound K r) (norm_nonneg _))

private def kernelLinear (K : BoundedKernel) : RealRadialL2 →ₗ[ℝ] RealRadialL2 where
  toFun f := (response_memLp K f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(response_memLp K (f + g)).coeFn_toLp,
      Lp.coeFn_add ((response_memLp K f).toLp _) ((response_memLp K g).toLp _),
      (response_memLp K f).coeFn_toLp, (response_memLp K g).coeFn_toLp] with r hr ha hf hg
    rw [hr, ha, Pi.add_apply, hf, hg, inner_add_right]
  map_smul' k f := by
    apply Lp.ext
    filter_upwards [(response_memLp K (k • f)).coeFn_toLp,
      Lp.coeFn_smul k ((response_memLp K f).toLp _),
      (response_memLp K f).coeFn_toLp] with r hr ha hf
    rw [RingHom.id_apply, hr, ha, Pi.smul_apply, hf, real_inner_smul_right, smul_eq_mul]

def integralOperator (K : BoundedKernel) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  (kernelLinear K).mkContinuous K.bound fun f => by
    have h : ‖kernelLinear K f‖ ≤ (K.bound * ‖f‖) * ‖radialOne‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(response_memLp K f).coeFn_toLp, radialOne_coe] with r hr h1
      change ‖((response_memLp K f).toLp _) r‖ ≤ _
      rw [hr, h1, norm_one, mul_one]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (row_bound K r) (norm_nonneg _))
    simpa only [radialOne_norm, mul_one] using h

theorem integralOperator_coe (K : BoundedKernel) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure,
      integralOperator K f r = ∫ s, K.value r s * f s ∂radialMeasure :=
  (response_memLp K f).coeFn_toLp.mono fun r hr => hr.trans (row_pair K r f)

private theorem pair_integrable (K : BoundedKernel) (f g : RealRadialL2) :
    Integrable (fun p : ℝ × ℝ => g p.1 * (K.value p.1 p.2 * f p.2))
      (radialMeasure.prod radialMeasure) := by
  have hf := ((Lp.memLp f).integrable (by norm_num)).norm
  have hg := ((Lp.memLp g).integrable (by norm_num)).norm
  apply ((hg.mul_prod hf).const_mul K.bound).mono'
  · exact (((Lp.stronglyMeasurable g).measurable.comp measurable_fst).mul
      (K.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp
        measurable_snd))).aestronglyMeasurable
  · filter_upwards with p
    rw [norm_mul, norm_mul]
    change _ ≤ K.bound * (‖g p.1‖ * ‖f p.2‖)
    calc
      _ ≤ ‖g p.1‖ * (K.bound * ‖f p.2‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (K.norm_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

theorem integralOperator_symmetric (K : BoundedKernel) :
    (integralOperator K).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪integralOperator K f, g⟫_ℝ = ⟪f, integralOperator K g⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ r, ∫ s, g r * (K.value r s * f s) ∂radialMeasure ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [integralOperator_coe K f] with r hr
      rw [integral_const_mul]
      change g r * integralOperator K f r = _
      rw [hr]
    _ = ∫ s, ∫ r, g r * (K.value r s * f s) ∂radialMeasure ∂radialMeasure :=
      integral_integral_swap (pair_integrable K f g)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [integralOperator_coe K g] with s hs
      change _ = integralOperator K g s * f s
      rw [hs, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with r
      rw [K.symmetric s r]
      ring

theorem integralOperator_square_partial {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (K : BoundedKernel) (s : Finset ι) :
    ∑ i ∈ s, ‖integralOperator K (b i)‖ ^ 2 ≤ K.bound ^ 2 := by
  let g (i : ι) := integralOperator K (b i)
  have hnorm (i : ι) : ‖g i‖ ^ 2 = ∫ r, ‖g i r‖ ^ 2 ∂radialMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hconst : (∫ _ : ℝ, K.bound ^ 2 ∂radialMeasure) = K.bound ^ 2 := by
    simp [radialMeasure]
  rw [← hconst]
  simp_rw [show ∀ i, ‖integralOperator K (b i)‖ ^ 2 =
    ∫ r, ‖g i r‖ ^ 2 ∂radialMeasure from hnorm]
  rw [← integral_finset_sum _ fun i _ =>
    (Lp.memLp (g i)).integrable_norm_pow (p := 2) (by norm_num)]
  apply integral_mono_ae
    (integrable_finset_sum s fun i _ =>
      (Lp.memLp (g i)).integrable_norm_pow (p := 2) (by norm_num)) (integrable_const _)
  have hform : ∀ᵐ r ∂radialMeasure, ∀ i ∈ s, g i r = ⟪b i, row K r⟫_ℝ := by
    apply (Filter.eventually_all_finset s).mpr
    intro i _
    filter_upwards [integralOperator_coe K (b i)] with r hr
    exact hr.trans ((row_pair K r (b i)).symm.trans (real_inner_comm _ _))
  filter_upwards [hform] with r hr
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun z : ℝ => ‖z‖ ^ 2) (hr i hi)]
  exact (b.orthonormal.sum_inner_products_le (s := s) (row K r)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (row_bound K r) 2)

theorem integralOperator_square_columns {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (K : BoundedKernel) :
    Summable (fun i => ‖integralOperator K (b i)‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (integralOperator_square_partial b K)

theorem integralOperator_compact (K : BoundedKernel) : IsCompactOperator (integralOperator K) := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℝ RealRadialL2
  exact UV.CollarEigenmode.compact_of_square_columns b _ (integralOperator_square_columns b K)

theorem integralOperator_eigenbasis (K : BoundedKernel) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      ∀ i, integralOperator K (b i) = e i • b i :=
  UV.CollarEigenmode.compact_symmetric_eigenbasis _
    (integralOperator_compact K) (integralOperator_symmetric K)

end UV.WeightedRadialKernel

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Bounded radial kernel audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadialKernel.row_coe,
    `UV.WeightedRadialKernel.row_bound,
    `UV.WeightedRadialKernel.row_pair,
    `UV.WeightedRadialKernel.integralOperator_coe,
    `UV.WeightedRadialKernel.integralOperator_symmetric,
    `UV.WeightedRadialKernel.integralOperator_square_partial,
    `UV.WeightedRadialKernel.integralOperator_square_columns,
    `UV.WeightedRadialKernel.integralOperator_compact,
    `UV.WeightedRadialKernel.integralOperator_eigenbasis]
  for name in roots do
    unless env.contains name do throwError "Missing bounded radial kernel root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved bounded radial kernel axiom {dependency}"
  Lean.logInfo m!"Bounded radial kernel roots passed: {roots.size}"
  Lean.logInfo m!"Bounded radial kernel namespace audit passed: {names.length}"
  Lean.logInfo m!"Bounded radial kernel transitive axioms: {state.axioms.toList}"
