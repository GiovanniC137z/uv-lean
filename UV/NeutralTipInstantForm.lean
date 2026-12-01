import UV.NeutralTipChargeTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import UV.NeutralTipMaxwell
import Mathlib.MeasureTheory.Function.L2Space

/-! Polarized short-time derivatives for a lower-bounded spectral
multiplication representation. Only a first absolute cross moment is
needed. No second energy moment or operator-domain hypothesis is used. -/
noncomputable section
namespace UV.NeutralTipCharge
open Real MeasureTheory Filter Set
open scoped Topology

private def spectralQuotient (energy t : ℝ) : ℝ := (1-exp (-(t*energy)))/t

private theorem scalar_spectral_limit (E : ℝ) :
    Tendsto (spectralQuotient E) (𝓝[>] (0:ℝ)) (𝓝 E) := by
  let f := fun t : ℝ => 1-exp (-(t*E))
  have H (t : ℝ) : HasDerivAt f (exp (-(t*E))*E) t := by
    simpa only [one_mul,neg_neg,mul_neg] using
      (((hasDerivAt_id t).mul_const E).neg.exp.const_sub 1)
  have h : Tendsto (slope f 0) (𝓝[>] (0:ℝ)) (𝓝 (exp (-(0*E))*E)) :=
    (hasDerivAt_iff_tendsto_slope.mp (H 0)).mono_left
      (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht))
  have he : slope f 0 = spectralQuotient E := by
    funext t
    simp [slope_def_field,f,spectralQuotient]
  simpa only [he,zero_mul,neg_zero,exp_zero,one_mul] using h

private theorem small_exp_bound {L E t : ℝ} (hL : L≤E) (ht : t ∈ Icc (0:ℝ) 1) :
    exp (-(t*E)) ≤ exp (max 0 (-L)) := by
  apply exp_le_exp.mpr
  rw [←mul_neg]
  exact (mul_le_mul_of_nonneg_left ((neg_le_neg hL).trans (le_max_right ..)) ht.1).trans
    (mul_le_of_le_one_left (le_max_left ..) ht.2)

private theorem scalar_spectral_bound {L E t : ℝ} (hL : L≤E) (ht : t∈ Ioo (0:ℝ) 1) :
    |spectralQuotient E t| ≤ exp (max 0 (-L))*|E| := by
  let f := fun s : ℝ => 1-exp (-(s*E))
  have hd (s : ℝ) : HasDerivAt f (exp (-(s*E))*E) s := by
    simpa only [one_mul,neg_neg,mul_neg] using (((hasDerivAt_id s).mul_const E).neg.exp.const_sub 1)
  have H := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s hs => (show ‖exp (-(s*E))*E‖≤exp (max 0 (-L))*|E| by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (small_exp_bound hL hs) (abs_nonneg _)))
    (left_mem_Icc.mpr zero_le_one) (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)
  rw [spectralQuotient,abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
  simpa only [f,zero_mul,neg_zero,exp_zero,sub_self,sub_zero,Real.norm_eq_abs,abs_of_pos ht.1] using H

variable {X : Type*} [MeasurableSpace X]

/-- With zero total cross mass the neutral off-diagonal heat amplitude
has a right derivative determined by its first energy moment. The
spectral density may be complex, and the lower spectral bound may be negative. -/
theorem spectral_first_cross_moment (μ : Measure X) {E : X→ℝ} {ρ : X→ℂ} (hmE : Measurable E)
    (hmρ : Measurable ρ) (hρ : Integrable ρ μ) (hM : Integrable (fun x => |E x| *‖ρ x‖) μ)
    {L : ℝ} (hL : ∀ᵐ x ∂μ, L≤E x) (h₀ : ∫ x,ρ x ∂μ = 0) :
    Tendsto (fun t : ℝ => -(∫ x, (exp (-(t*E x)):ℂ)*ρ x ∂μ)/(t:ℂ)) (𝓝[>] 0)
      (𝓝 (∫ x,(E x:ℂ)*ρ x ∂μ)) := by
  let M := exp (max 0 (-L))
  let A := fun t : ℝ => fun x => (exp (-(t*E x)):ℂ)*ρ x
  let Q := fun t : ℝ => fun x => (spectralQuotient (E x) t:ℂ)*ρ x
  have hA (t) : Measurable (A t) :=
    (Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hmE).neg.exp)).mul hmρ
  have hQ (t) : Measurable (Q t) := by
    apply Measurable.mul _ hmρ
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_const.sub (measurable_const.mul hmE).neg.exp).div_const _)
  have H : Tendsto (fun t => ∫ x,Q t x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ x,(E x:ℂ)*ρ x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => M*(|E x| *‖ρ x‖))
    · exact .of_forall fun t => (hQ t).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [hL] with x hx
      change ‖((spectralQuotient (E x) t:ℝ):ℂ)*ρ x‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (scalar_spectral_bound hx ht) (norm_nonneg _)
    · exact hM.const_mul M
    · exact .of_forall fun x => (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (scalar_spectral_limit (E x))).mul_const (ρ x)
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hi : Integrable (A t) μ := (hρ.norm.const_mul M).mono' (hA t).aestronglyMeasurable (by
    filter_upwards [hL] with x hx
    change ‖((exp (-(t*E x)):ℂ))*ρ x‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (small_exp_bound hx ⟨ht.1.le,ht.2.le⟩) (norm_nonneg _))
  have eq (x) : Q t x = (ρ x-A t x)/(t:ℂ) := by
    simp only [Q,A,spectralQuotient,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  simp_rw [eq]
  rw [integral_div,integral_sub hρ hi,h₀,zero_sub]

/-- The form-domain conditions of a lower-bounded spectral multiplication
operator use one power of |E| and the squared moduli of the two vectors.
They supply the first absolute cross moment by polarization. -/
theorem spectral_form_vectors (μ : Measure X) {E : X→ℝ} {w v : X→ℂ} (hmE : Measurable E)
    (hw : Measurable w) (hv : Measurable v) {L : ℝ} (hL : ∀ᵐ x ∂μ,L≤E x)
    (W : Integrable (fun x => (1+|E x|)*‖w x‖^2) μ)
    (V : Integrable (fun x => (1+|E x|)*‖v x‖^2) μ)
    (orth : ∫ x,star (w x)*v x ∂μ = 0) :
    Tendsto (fun t : ℝ => -(∫ x,(exp (-(t*E x)):ℂ)*(star (w x)*v x) ∂μ)/(t:ℂ)) (𝓝[>] 0)
      (𝓝 (∫ x,(E x:ℂ)*(star (w x)*v x) ∂μ)) := by
  let ρ := fun x => star (w x)*v x
  have hρ : Measurable ρ := ((Complex.continuous_conj.measurable.comp hw).mul hv)
  have hi := (W.add V).div_const 2
  have hpoint (x) : (1+|E x|)*‖ρ x‖ ≤ ((1+|E x|)*‖w x‖^2+(1+|E x|)*‖v x‖^2)/2 := by
    simp only [ρ,norm_mul,norm_star]
    have h : ‖w x‖*‖v x‖ ≤ (‖w x‖^2+‖v x‖^2)/2 := by nlinarith [sq_nonneg (‖w x‖-‖v x‖)]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  apply spectral_first_cross_moment μ hmE hρ _ _ hL orth
  · apply hi.mono' hρ.aestronglyMeasurable
    exact .of_forall fun x => (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (E x)] : 1≤1+|E x|)).trans (hpoint x)
  · apply hi.mono' (hmE.abs.mul hρ.norm).aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_right (by linarith : |E x| ≤ 1+|E x|) (norm_nonneg _)).trans (hpoint x)

/-- A normalized spectral vacuum has slab amplitude approaching one,
even for a Hamiltonian with a negative lower bound. -/
theorem vacuum_slab_at_zero (μ : Measure X) {E : X→ℝ} {v : X→ℂ} (hmE : Measurable E) (hv : Measurable v)
    {L : ℝ} (hL : ∀ᵐ x ∂μ,L≤E x) (hi : Integrable (fun x => ‖v x‖^2) μ)
    (hn : ∫x,‖v x‖^2 ∂μ = 1) :
    Tendsto (fun t : ℝ => ∫ x, exp (-(t*E x))*‖v x‖^2 ∂μ) (𝓝[>] 0) (𝓝 1) := by
  rw [←hn]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => exp (max 0 (-L))*‖v x‖^2)
  · exact .of_forall (fun t => (((measurable_const.mul hmE).neg.exp).mul (hv.norm.pow_const 2)).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards [hL] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (small_exp_bound hx ⟨ht.1.le,ht.2.le⟩) (sq_nonneg _)
  · exact hi.const_mul _
  · apply Filter.Eventually.of_forall
    intro x
    have h : Continuous (fun t : ℝ => exp (-(t*E x))*‖v x‖^2) := by fun_prop
    simpa only [zero_mul,neg_zero,exp_zero,one_mul] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))

/-- The proposed hopping matrix element on the physical radial
interval with the centered heat law at lapse κr and transverse Maxwell
variance. The equality of this matrix element with the Hamiltonian
form is the explicit model-identification hypothesis below. -/
def instantaneousHoppingForm (δ : Fin 3→ℝ) (V κ e g : ℝ) (ψ : ℝ→ℂ) : ℝ :=
  g*∫ r in Ioc (0:ℝ) 1,r^4*‖ψ r‖^2*
    ∫ z,exp (-(e^2*UV.NeutralTipMaxwell.variance δ V r z)/2) ∂heatStepLaw (κ*r)

/-- Dividing the off-diagonal amplitude by a vacuum tending to one
preserves its initial polarized form. If the off-diagonal form has the
specified hopping value, its normalized limit is exactly that value. -/
theorem instantaneous_hopping_limit (μ : Measure X) {E : X→ℝ} {w v : X→ℂ}
    (hmE : Measurable E) (hw : Measurable w) (hv : Measurable v) {L : ℝ} (hL : ∀ᵐ x ∂μ,L≤E x)
    (W : Integrable (fun x => (1+|E x|)*‖w x‖^2) μ) (V : Integrable (fun x => (1+|E x|)*‖v x‖^2) μ)
    (orth : ∫ x,star (w x)*v x ∂μ = 0) {vac : ℝ→ℂ} (hZ : Tendsto vac (𝓝[>] 0) (𝓝 1))
    (δ : Fin 3→ℝ) (vol κ e g : ℝ) (ψ : ℝ→ℂ)
    (hop : (∫ x,(E x:ℂ)*(star (w x)*v x) ∂μ) = (instantaneousHoppingForm δ vol κ e g ψ:ℂ)) :
    Tendsto (fun t : ℝ => -(∫ x,(exp (-(t*E x)):ℂ)*(star (w x)*v x) ∂μ)/vac t/(t:ℂ))
      (𝓝[>] 0) (𝓝 (instantaneousHoppingForm δ vol κ e g ψ:ℂ)) := by
  have H := (spectral_form_vectors μ hmE hw hv hL W V orth).div hZ one_ne_zero
  rw [hop,div_one] at H
  exact H.congr fun t => div_right_comm ..

private theorem heatMultiplier_memLp (μ : Measure X) {E : X→ℝ} (hmE : Measurable E) {L : ℝ}
    (hL : ∀ᵐ x ∂μ,L≤E x) (v : Lp ℂ 2 μ) (t : ℝ) :
    MemLp (fun x => (exp (-(max t 0*E x)):ℂ)*v x) 2 μ := by
  let s := max t 0
  let F := fun x => ((exp (-(s*E x)):ℝ):ℂ)*v x
  have hF : Measurable F := (Complex.continuous_ofReal.measurable.comp
    ((measurable_const.mul hmE).neg.exp)).mul (Lp.stronglyMeasurable v).measurable
  have hv := (Lp.memLp v).const_mul' ((exp (-(s*L)):ℝ):ℂ)
  apply hv.of_le hF.aestronglyMeasurable
  filter_upwards [hL] with x hx
  simp only [F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx (le_max_right ..))))
    (norm_nonneg _)

/-- The spectral heat action on an actual L² vector, with nonnegative
time selected by the positive part. Its multiplier is globally bounded
on the spectral support for each time. -/
def spectralHeatVector (μ : Measure X) {E : X→ℝ} (hmE : Measurable E) {L : ℝ}
    (hL : ∀ᵐ x ∂μ,L≤E x) (v : Lp ℂ 2 μ) (t : ℝ) : Lp ℂ 2 μ :=
  (heatMultiplier_memLp μ hmE hL v t).toLp _

/-- The polarized derivative as an L² inner product of orthogonal
spectral vectors. Representatives only enter inside absolutely
integrable expressions. -/
theorem spectral_heat_form_limit (μ : Measure X) {E : X→ℝ} (hmE : Measurable E) {L : ℝ}
    (hL : ∀ᵐ x ∂μ,L≤E x) (w v : Lp ℂ 2 μ) (orth : inner ℂ w v=0)
    (W : Integrable (fun x => (1+|E x|)*‖w x‖^2) μ) (V : Integrable (fun x => (1+|E x|)*‖v x‖^2) μ) :
    Tendsto (fun t : ℝ => -inner ℂ w (spectralHeatVector μ hmE hL v t)/(t:ℂ)) (𝓝[>] 0)
      (𝓝 (∫ x,(E x:ℂ)*(star (w x)*v x) ∂μ)) := by
  have O : ∫ x,star (w x)*v x ∂μ = 0 := by
    rw [←orth,L2.inner_def]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change star (w x)*v x=inner ℂ (w x) (v x)
      rw [RCLike.inner_apply,mul_comm]; rfl
  have H := spectral_form_vectors μ hmE (Lp.stronglyMeasurable w).measurable (Lp.stronglyMeasurable v).measurable
    hL W V O
  have eq (t : ℝ) (ht : 0≤t) : inner ℂ w (spectralHeatVector μ hmE hL v t) =
      ∫ x,(exp (-(t*E x)):ℂ)*(star (w x)*v x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have he : (fun x => spectralHeatVector μ hmE hL v t x) =ᵐ[μ]
        (fun x => (exp (-(max t 0*E x)):ℂ)*v x) := (heatMultiplier_memLp μ hmE hL v t).coeFn_toLp
    filter_upwards [he] with x hx
    change inner ℂ (w x) (spectralHeatVector μ hmE hL v t x) = _
    rw [RCLike.inner_apply,hx,max_eq_left ht]
    change ((exp (-(t*E x)):ℂ)*v x)*star (w x) = _
    ring
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  rw [eq t (le_of_lt ht)]

end UV.NeutralTipCharge
