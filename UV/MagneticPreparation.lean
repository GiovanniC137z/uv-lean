import UV.MagneticBridgeTrace

/-! Magnetic response for fixed positive preparations. The endpoint
representation is a hypothesis, with signed complex matrix elements.
No common eigenvectors of the preparation and the heat operator are used. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace UV.ContinueNormalHolonomy
open private magneticTailBound cardinal_remainder_nonneg from UV.ContinueNormalHolonomyMagnetic

variable {H ι Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]

/-- Matrix elements can be signed or complex. The absolute integral bound
is the contraction estimate on the moduli of the two endpoint vectors. -/
structure MagneticEndpoints (μ : Measure Ω) (S : Ω → ℝ) (L : ℝ)
    (U : H →L[ℂ] H) (D : ℝ → H →L[ℂ] H) where
  clock_meas : Measurable S
  clock_range : ∀ᵐ ω ∂μ, 0 < S ω ∧ S ω ≤ L
  amp : H → H → Ω → ℂ
  int_amp : ∀ v w, Integrable (amp v w) μ
  contraction : ∀ v w, (∫ ω, ‖amp v w ω‖ ∂μ) ≤ ‖v‖*‖w‖
  zero_field : ∀ v w, ⟪v,U w⟫_ℂ = ∫ ω, amp v w ω ∂μ
  loss : ∀ b v w, ⟪v,D b w⟫_ℂ = ∫ ω, (scalarMagneticLoss b (S ω)) • amp v w ω ∂μ

variable {μ : Measure Ω} {S : Ω → ℝ} {L : ℝ}
    {U : H →L[ℂ] H} {D : ℝ → H →L[ℂ] H}

private theorem op_bound (A : H →L[ℂ] H) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ v w, ‖⟪v,A w⟫_ℂ‖ ≤ M * (‖v‖ * ‖w‖)) : ‖A‖ ≤ M := by
  apply A.opNorm_le_bound hm
  intro w
  by_cases hz : A w = 0
  · rw [hz,norm_zero]; positivity
  have hb := h (A w) w
  rw [inner_self_eq_norm_sq_to_K] at hb
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  simpa [mul_left_comm M,pow_two] using hb

theorem endpoint_heat_contraction (e : MagneticEndpoints μ S L U D) : ‖U‖ ≤ 1 := by
  apply op_bound U zero_le_one
  intro v w
  rw [e.zero_field,one_mul]
  exact (norm_integral_le_integral_norm _).trans (e.contraction v w)

private def cost (L : ℝ) := magneticTailBound / (4*π)^2 * L^2

private theorem cost_nn (L : ℝ) : 0 ≤ cost L := by
  unfold cost magneticTailBound
  have h := cardinal_remainder_nonneg 1
  positivity

theorem endpoint_loss_op_bound (e : MagneticEndpoints μ S L U D)
    {b : ℝ} (hb : |b| * L ≤ 1) :
    ‖D b - (scalarMagneticQuadratic * b^2) • U‖ ≤ cost L * b^4 := by
  have hn := cost_nn L
  apply op_bound _ (by positivity)
  intro v w
  let q := scalarMagneticQuadratic*b^2
  let A := e.amp v w
  let f (ω : Ω) := scalarMagneticLoss b (S ω)
  have hA : Integrable A μ := e.int_amp v w
  have hf : Measurable f := (scalarMagneticLoss_measurable b).comp e.clock_meas
  have est : ∀ᵐ ω ∂μ, ‖(f ω-q) • A ω‖ ≤ cost L * b^4 * ‖A ω‖ := by
    filter_upwards [e.clock_range] with ω h
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hs : |b*S ω| ≤ 1 := by
      rw [abs_mul,abs_of_pos h.1]
      exact (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)).trans hb
    apply (scalarMagneticLoss_uniform h.1 hs).trans
    unfold cost
    rw [mul_right_comm _ (L^2)]
    have hi := cost_nn 1
    simp [cost] at hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le h.2 _) (by positivity)
  have hi : Integrable (fun ω => (f ω-q) • A ω) μ :=
    (hA.norm.const_mul _).mono' ((hf.sub measurable_const).aestronglyMeasurable.smul
      hA.aestronglyMeasurable) est
  have hj : Integrable (fun ω => f ω • A ω) μ := by
    convert hi.add (hA.smul q) using 1
    funext ω
    simp [sub_smul]
  have hq : Integrable (fun ω => q • A ω) μ := hA.smul q
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,
    ← Complex.coe_smul,inner_smul_right,← Complex.real_smul,e.loss,e.zero_field,←integral_smul,
    ←integral_sub hj hq]
  simp_rw [←sub_smul]
  apply (norm_integral_le_of_norm_le (hA.norm.const_mul _) est).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (e.contraction v w) (by positivity)

theorem endpoint_quadratic_norm (e : MagneticEndpoints μ S L U D) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • D b) (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic • U)) := by
  have h : Tendsto (fun b : ℝ => b) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lim := (h.pow 2).const_mul (cost L)
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero_norm' _ lim
  filter_upwards [self_mem_nhdsWithin,(h.abs.mul_const L).eventually
    (gt_mem_nhds (by simp : |(0:ℝ)| * L < 1))] with b hb hs
  have hn : b ≠ 0 := hb
  have eq : (b^2)⁻¹ • D b - scalarMagneticQuadratic • U =
      (b^2)⁻¹ • (D b - (scalarMagneticQuadratic*b^2) • U) := by
    rw [smul_sub,smul_smul,show (b^2)⁻¹*(scalarMagneticQuadratic*b^2) = scalarMagneticQuadratic by
      field_simp]
  rw [norm_norm,eq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (b^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (endpoint_loss_op_bound e (le_of_lt hs))
    (by positivity : 0 ≤ (b^2)⁻¹)).trans_eq (show _ = cost L * b^2 by field_simp)

/-- Real part of the prepared heat pairing, in a positive summable
rank-one decomposition. The vectors need not diagonalize the heat. -/
def prepared (p : ι → ℝ) (v : ι → H) (A : H →L[ℂ] H) :=
  ∑' i, p i * (⟪v i,A (v i)⟫_ℂ).re

private theorem unit_entry (A : H →L[ℂ] H) (w : H) (hw : ‖w‖=1) :
    ‖(⟪w,A w⟫_ℂ).re‖ ≤ ‖A‖ := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  simpa [hw] using A.le_opNorm w

theorem prepared_strong_limit {p : ι → ℝ} (hs : Summable p)
    {v : ι → H} (hv : ∀ i, ‖v i‖=1)
    {E : ℝ → H →L[ℂ] H} (hb : ∀ t, 0<t → ‖E t‖ ≤ 1)
    (hE : ∀ w, Tendsto (fun t => E t w) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun t => prepared p v (E t)) (𝓝[>] 0) (𝓝 (∑' i, p i)) := by
  apply tendsto_tsum_of_dominated_convergence hs.norm
  · intro i
    have h := Complex.continuous_re.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=v i)).inner (𝕜:=ℂ) (hE (v i)))
    simpa [Function.comp_def,inner_self_eq_norm_sq_to_K,hv] using h.const_mul (p i)
  filter_upwards [self_mem_nhdsWithin] with t ht i
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((unit_entry _ _ (hv i)).trans (hb _ ht))

theorem prepared_quadratic (e : MagneticEndpoints μ S L U D)
    {p : ι → ℝ} (hs : Summable p) {v : ι → H} (hv : ∀ i, ‖v i‖=1) :
    Tendsto (fun b : ℝ => prepared p v (D b) / b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v U)) := by
  have smul (a : ℝ) (A : H →L[ℂ] H) : prepared p v (a • A) = a * prepared p v A := by
    unfold prepared
    rw [←tsum_mul_left]
    apply tsum_congr
    intro i
    rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
      Complex.re_ofReal_mul,mul_left_comm]
  have lim := endpoint_quadratic_norm e
  let M := ‖scalarMagneticQuadratic • U‖ + 1
  have h : Tendsto (fun b : ℝ => prepared p v ((b^2)⁻¹ • D b)) (𝓝[≠] 0)
      (𝓝 (prepared p v (scalarMagneticQuadratic • U))) := by
    apply tendsto_tsum_of_dominated_convergence (hs.norm.mul_right M)
    · intro i
      have he : Continuous (fun A : H →L[ℂ] H => p i * (⟪v i,A (v i)⟫_ℂ).re) := by fun_prop
      exact he.continuousAt.tendsto.comp lim
    filter_upwards [lim.norm.eventually (gt_mem_nhds (lt_add_one _))] with b hb i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((unit_entry _ _ (hv i)).trans (le_of_lt hb)) (norm_nonneg _)
  simpa only [smul,div_eq_inv_mul] using h

/-- Nonzero positive preparations need only be presented as a summable
mixture of unit vectors. Strong continuity is required at zero only. -/
theorem prepared_divergence {p : ι → ℝ} (hs : Summable p) (hp : ∀ i, 0 ≤ p i)
    (hne : ∃ i, 0 < p i) {v : ι → H} (hv : ∀ i, ‖v i‖=1)
    {E : ℝ → H →L[ℂ] H} (hb : ∀ t, 0<t → ‖E t‖ ≤ 1)
    (hE : ∀ w, Tendsto (fun t => E t w) (𝓝[>] 0) (𝓝 w)) {T : ℝ} (hT : 0<T) :
    ¬ IntegrableOn (fun t => scalarMagneticQuadratic * prepared p v (E t) / t) (Ioc 0 T) := by
  obtain ⟨i,hi⟩ := hne
  exact preparedMagneticProperTime_not_integrable (hs.tsum_pos hp i hi) hT
    (prepared_strong_limit hs hv hb hE)

/-- Quantitative logarithmic coefficient. Every sufficiently short
positive interval obeys the same relative-to-log error estimate. -/
theorem prepared_log_estimate [Countable ι] {p : ι → ℝ} (hs : Summable p)
    {v : ι → H} (hv : ∀ i, ‖v i‖=1)
    {E : ℝ → H →L[ℂ] H} (hb : ∀ t, 0<t → ‖E t‖ ≤ 1)
    (hE : ∀ w, Tendsto (fun t => E t w) (𝓝[>] 0) (𝓝 w))
    (hm : ∀ w, Measurable fun t => (⟪w,E t w⟫_ℂ).re)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 < x → x ≤ y → y < δ →
      |(∫ t in Ioc x y, scalarMagneticQuadratic * prepared p v (E t) / t) -
        scalarMagneticQuadratic * (∑' i, p i) * Real.log (y/x)| ≤ η * Real.log (y/x) := by
  let F (t : ℝ) := scalarMagneticQuadratic * prepared p v (E t)
  let m := scalarMagneticQuadratic * (∑' i, p i)
  have meas : Measurable F := by
    apply Measurable.const_mul
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
      (f := fun I t => ∑ i ∈ I, p i * (⟪v i,E t (v i)⟫_ℂ).re)
      (fun I => Finset.measurable_sum I (fun i _ => (hm _).const_mul _))
    apply tendsto_pi_nhds.mpr
    intro t
    apply Summable.hasSum
    apply Summable.of_norm_bounded (hs.norm.mul_right ‖E t‖)
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (unit_entry _ _ (hv i)) (norm_nonneg _)
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 m) :=
    (prepared_strong_limit hs hv hb hE).const_mul _
  obtain ⟨δ,hδ,hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Metric.tendsto_nhds.mp hlim) η hη)
  refine ⟨δ,hδ,?_⟩
  intro x y hx hxy hy
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc x y) := by
    exact (show ContinuousOn (fun t : ℝ => t⁻¹) (Icc x y) from
      continuousOn_id.inv₀ fun t ht => (hx.trans_le ht.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : ∀ᵐ t ∂volume.restrict (Ioc x y), ‖F t/t - m*t⁻¹‖ ≤ η * t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := hx.trans ht.1
    have hn : dist (F t) m < η := hnear (show t ∈ Ioo 0 δ from ⟨hp,ht.2.trans_lt hy⟩)
    rw [div_eq_mul_inv,←sub_mul,norm_mul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
    rw [dist_eq_norm] at hn
    exact mul_le_mul_of_nonneg_right hn.le (inv_pos.mpr hp).le
  have hj : IntegrableOn (fun t => F t/t - m*t⁻¹) (Ioc x y) :=
    (hi.const_mul η).mono' (by fun_prop) he
  have hf : IntegrableOn (fun t => F t/t) (Ioc x y) := by
    unfold IntegrableOn
    convert hj.add (hi.const_mul m) using 1
    funext t
    simp
  have h := norm_integral_le_of_norm_le (hi.const_mul η) he
  rw [integral_sub hf (hi.const_mul m),integral_const_mul,integral_const_mul,
    ←intervalIntegral.integral_of_le (f := fun t : ℝ => t⁻¹) hxy, integral_inv_of_pos hx (hx.trans_le hxy),
    Real.norm_eq_abs] at h
  exact h

/-- To check absolute endpoint contraction it suffices to control the two
endpoint marginals separately. X already includes the bra conjugation. -/
def endpointsOfMarginals (hS : Measurable S) (hL : ∀ᵐ ω ∂μ, 0 < S ω ∧ S ω ≤ L)
    (X Y : H → Ω → ℂ)
    (hX : ∀ v, MemLp (X v) 2 μ) (hY : ∀ w, MemLp (Y w) 2 μ)
    (bx : ∀ v, (∫ ω, ‖X v ω‖^2 ∂μ) ≤ ‖v‖^2)
    (by' : ∀ w, (∫ ω, ‖Y w ω‖^2 ∂μ) ≤ ‖w‖^2)
    (hu : ∀ v w, ⟪v,U w⟫_ℂ = ∫ ω, X v ω * Y w ω ∂μ)
    (hd : ∀ b v w, ⟪v,D b w⟫_ℂ =
      ∫ ω, scalarMagneticLoss b (S ω) • (X v ω * Y w ω) ∂μ) :
    MagneticEndpoints μ S L U D where
  clock_meas := hS
  clock_range := hL
  amp v w ω := X v ω * Y w ω
  int_amp v w := (hX v).integrable_mul (hY w)
  zero_field := hu
  loss := hd
  contraction v w := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all μ fun ω => norm_nonneg (X v ω)) (ae_of_all μ fun ω => norm_nonneg (Y w ω))
      (by simpa using (hX v).norm) (by simpa using (hY w).norm)
    simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at h
    simp only [norm_mul]
    exact h.trans (mul_le_mul (by simpa using Real.sqrt_le_sqrt (bx v))
      (by simpa using Real.sqrt_le_sqrt (by' w)) (sqrt_nonneg _) (norm_nonneg _))

/-- Fixed field, shrinking time. Endpoint laws and clocks can change
with t, while the preparation remains fixed. -/
theorem prepared_fixed_field {p : ι → ℝ} (hs : Summable p) {v : ι → H} (hv : ∀ i, ‖v i‖=1)
    {E : ℝ → H →L[ℂ] H} {W : ℝ → ℝ → H →L[ℂ] H}
    {ν : ℝ → Measure Ω} {s : ℝ → Ω → ℝ} {C : ℝ}
    (e : ∀ t, 0<t → MagneticEndpoints (ν t) (s t) (C*t) (E t) (W t))
    (hE : ∀ w, Tendsto (fun t => E t w) (𝓝[>] 0) (𝓝 w)) (b : ℝ) :
    Tendsto (fun t => prepared p v (W t b)) (𝓝[>] 0)
      (𝓝 (scalarMagneticQuadratic * b^2 * ∑' i, p i)) := by
  let q := scalarMagneticQuadratic*b^2
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hL : Tendsto (fun t : ℝ => |b| * (C*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul C).const_mul |b|
  have hn : Tendsto (fun t => cost (C*t)*b^4) (𝓝[>] 0) (𝓝 0) := by
    simpa [cost] using (show Continuous (fun t => cost (C*t)*b^4) by unfold cost; fun_prop).continuousAt.tendsto.comp ht
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖W t b - q • E t‖ ≤ cost (C*t)*b^4 := by
    filter_upwards [self_mem_nhdsWithin,hL.eventually (gt_mem_nhds zero_lt_one)] with t h h'
    exact endpoint_loss_op_bound (e t h) (le_of_lt h')
  have hd : Tendsto (fun t => W t b - q • E t) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' he hn
  rw [←tsum_mul_left]
  apply tendsto_tsum_of_dominated_convergence (hs.norm.mul_right (1+‖q‖))
  · intro i
    have h := ((show Continuous (fun A : H →L[ℂ] H => A (v i)) by fun_prop).continuousAt.tendsto.comp hd).add ((hE (v i)).const_smul q)
    have hw : Tendsto (fun t => W t b (v i)) (𝓝[>] 0) (𝓝 (q • v i)) := by simpa [Function.comp_def] using h
    have hi := Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=v i)).inner (𝕜:=ℂ) hw)
    simpa [Function.comp_def,←Complex.coe_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,
      hv,mul_comm] using hi.const_mul (p i)
  filter_upwards [self_mem_nhdsWithin,hd.norm.eventually (gt_mem_nhds (by simp :
    ‖(0:H →L[ℂ] H)‖ < 1))] with t h hd' i
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (unit_entry _ _ (hv i)).trans
  apply (norm_le_norm_sub_add (W t b) (q • E t)).trans
  rw [norm_smul]
  exact add_le_add (le_of_lt hd') (mul_le_of_le_one_right (norm_nonneg _)
    (endpoint_heat_contraction (e t h)))

end UV.ContinueNormalHolonomy
