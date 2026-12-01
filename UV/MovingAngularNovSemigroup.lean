import UV.MovingAngularNovDensity

/-! The charged spectral kernel acts on the actual radial eigenfunctions
and obeys the Chapman--Kolmogorov composition identity in radial volume. -/
noncomputable section
open MeasureTheory Real Set Filter
open UV.CollarEigenmode UV.ChargedBridge UV.ContinueCollarHSIdentity
open scoped Topology RealInnerProductSpace
namespace UV.MovingChargedDepth

private instance basisIndexCountable {J : AngularCharge} (b : ChargedBasis J) : Countable b.index :=
  countable_univ_iff.mp ((basis_square_trace J b).1.countable_support.mono (fun i _ => by
    have hE : 0<b.energy i := (by positivity : 0<2+((J:ℤ):ℝ)^2).trans (b.classicalMode i).energy_floor
    exact (pow_pos (inv_pos.mpr hE) 2).ne'))

private theorem kernel_uniform {J : AngularCharge} (b : ChargedBasis J) {T : ℝ} (hT : 0<T) :
    ∃ C : ℝ, 0≤C ∧ ∀ r ∈ Ioc 0 1, ∀ s ∈ Ioc 0 1,
      let term := fun i => |exp (-T*b.energy i)*b.u i r*b.u i s|
      Summable term ∧ (∑' i,term i) ≤ C := by
  let c := angularScale J / 2
  have hc : 0<c := half_pos (angularScale_pos J)
  have sc : (3*c)^2 < ((J:ℤ):ℝ)^2 := by
    dsimp [c,angularScale]
    nlinarith only [sq_abs ((J:ℤ):ℝ),sq_pos_of_ne_zero (by exact_mod_cast J.property : ((J:ℤ):ℝ) ≠ 0)]
  obtain ⟨C,hC,H⟩ := charged_heat_agmon J b hT hc sc
  refine ⟨C,hC,?_⟩
  intro r hr s hs
  have hh := H r hr s hs
  have he : exp (-c/r^3-c/s^3) ≤ 1 := exp_le_one_iff.mpr
    (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (pow_nonneg hr.1.le _)).trans
      (div_nonneg hc.le (pow_nonneg hs.1.le _))))
  exact ⟨hh.1,hh.2.trans (mul_le_of_le_one_right hC he)⟩

/-- Action of the charged kernel on an arbitrary integrable radial test.
The full series may be integrated termwise at every interior radius. -/
theorem charged_kernel_action {J : AngularCharge} (b : ChargedBasis J) {T : ℝ} (hT : 0<T)
    {r : ℝ} (hr : r ∈ Ioc 0 1) {f : ℝ → ℝ} (hf : Integrable f radialMeasure) :
    HasSum (fun i => exp (-T*b.energy i)*b.u i r*(∫ s,b.u i s*f s ∂radialMeasure))
      (∫ s,chargedSpectralKernel b T (r,s)*f s ∂radialMeasure) := by
  obtain ⟨C,_,cap⟩ := kernel_uniform b hT
  let term := fun (i : b.index) (s : ℝ) => exp (-T*b.energy i)*b.u i r*b.u i s
  let P := fun (I : Finset b.index) (s : ℝ) => (∑ i ∈ I,term i s)*f s
  have um (i : b.index) : AEStronglyMeasurable (b.u i) radialMeasure :=
    ((b.classicalMode i).cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hI (i) : Integrable (fun s => b.u i s*f s) radialMeasure := by
    exact hf.bdd_mul' (um i) ((ae_restrict_mem measurableSet_Ioc).mono (charged_mode_uniform J b i))
  have hP (I : Finset b.index) : AEStronglyMeasurable (P I) radialMeasure :=
    (I.aestronglyMeasurable_fun_sum (fun i _ => aestronglyMeasurable_const.mul (um i))).mul hf.aestronglyMeasurable
  have bound (I : Finset b.index) : ∀ᵐ s ∂radialMeasure, ‖P I s‖ ≤ C*‖f s‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    rw [show ‖P I s‖=|∑ i ∈ I,term i s| *‖f s‖ by simp only [P,norm_mul,Real.norm_eq_abs]]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (((cap r hr s hs).1.sum_le_tsum I
      (fun _ _ => abs_nonneg _)).trans (cap r hr s hs).2)
  have lim : ∀ᵐ s ∂radialMeasure, Tendsto (fun I => P I s) atTop
      (𝓝 (chargedSpectralKernel b T (r,s)*f s)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact (cap r hr s hs).1.of_abs.hasSum.mul_const (f s)
  have hg := tendsto_integral_filter_of_dominated_convergence (fun s => C*‖f s‖)
    (Eventually.of_forall hP) (Eventually.of_forall bound) (hf.norm.const_mul _) lim
  have eqn (I : Finset b.index) : (∫ s,P I s ∂radialMeasure) =
      ∑ i ∈ I,exp (-T*b.energy i)*b.u i r*(∫ s,b.u i s*f s ∂radialMeasure) := by
    simp only [P,Finset.sum_mul,term,mul_assoc]
    rw [integral_finset_sum I (fun i _ => ((hI i).const_mul _).const_mul _)]
    simp_rw [integral_const_mul]
  simpa only [eqn] using hg

/-- Each actual radial eigenfunction reproduces under the integral kernel
with its correct heat multiplier. -/
theorem charged_kernel_mode {J : AngularCharge} (b : ChargedBasis J) {T : ℝ} (hT : 0<T)
    {r : ℝ} (hr : r ∈ Ioc 0 1) (i : b.index) :
    (∫ s,chargedSpectralKernel b T (r,s)*b.u i s ∂radialMeasure) = exp (-T*b.energy i)*b.u i r := by
  classical
  have hu : Integrable (b.u i) radialMeasure :=
    ((b.classicalMode i).cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have H := (charged_kernel_action b hT hr hu).tsum_eq.symm
  have ortho (j : b.index) : (∫ s,b.u j s*b.u i s ∂radialMeasure) = if j=i then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp b.basis.orthonormal) j i
    rw [L2.inner_def] at h
    apply Eq.trans _ h
    apply integral_congr_ae
    filter_upwards [b.represents j,b.represents i] with s hj hi
    simp [hj,hi,mul_comm]
  rw [H]
  rw [tsum_eq_single i (by intro j hj; simp [ortho,hj])]
  simp [ortho]

theorem charged_kernel_symmetric {J : AngularCharge} (b : ChargedBasis J) (T r s : ℝ) :
    chargedSpectralKernel b T (r,s) = chargedSpectralKernel b T (s,r) :=
  tsum_congr (fun _ => by ring)

private theorem kernel_row_integrable {J : AngularCharge} (b : ChargedBasis J) {T : ℝ} (hT : 0<T)
    {r : ℝ} (hr : r ∈ Ioc 0 1) : Integrable (fun s => chargedSpectralKernel b T (r,s)) radialMeasure := by
  obtain ⟨C,_,cap⟩ := kernel_uniform b hT
  letI : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
  refine Integrable.of_bound ?_ C ?_
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset b.index))
      (f := fun I s => ∑ i ∈ I, exp (-T*b.energy i)*b.u i r*b.u i s)
    · intro I
      exact I.aestronglyMeasurable_fun_sum (fun i _ => aestronglyMeasurable_const.mul
        (((b.classicalMode i).cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      exact (cap r hr s hs).1.of_abs.hasSum
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    apply (norm_tsum_le_tsum_norm (f := fun i => exp (-T*b.energy i)*b.u i r*b.u i s) (cap r hr s hs).1).trans
    exact (cap r hr s hs).2

/-- At two positive slab times the full pointwise radial kernels compose
to the kernel for their sum. -/
theorem charged_kernel_compose {J : AngularCharge} (b : ChargedBasis J) {S T r s : ℝ}
    (hS : 0<S) (hT : 0<T) (hr : r ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) :
    (∫ x,chargedSpectralKernel b S (r,x)*chargedSpectralKernel b T (x,s) ∂radialMeasure) =
      chargedSpectralKernel b (S+T) (r,s) := by
  have H := charged_kernel_action b hS hr (kernel_row_integrable b hT hs)
  have mode (i) : (∫ x,b.u i x*chargedSpectralKernel b T (s,x) ∂radialMeasure) =
      exp (-T*b.energy i)*b.u i s := by
    simpa only [mul_comm (b.u i _)] using charged_kernel_mode b hT hs i
  simp_rw [charged_kernel_symmetric b T _ s]
  rw [←H.tsum_eq]
  apply tsum_congr
  intro i
  rw [mode,show -(S+T)*b.energy i = -S*b.energy i+ -T*b.energy i by ring,Real.exp_add]
  ring

/-- The ground transform preserves the composition law with the precise
endpoint factors and the stationary reference measure u²dr. -/
theorem intrinsic_kernel_compose {J : AngularCharge} (b : ChargedBasis J) {S T r s : ℝ}
    (hS : 0<S) (hT : 0<T) (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) (E₀ : ℝ)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hp : ∀ x ∈ Ioo 0 1, 0<u x) :
    (∫ x,intrinsicHeatDensity b S E₀ u (r,x)*intrinsicHeatDensity b T E₀ u (x,s) ∂radialLaw u) =
      intrinsicHeatDensity b (S+T) E₀ u (r,s) := by
  have H := charged_kernel_compose b hS hT ⟨hr.1,hr.2.le⟩ ⟨hs.1,hs.2.le⟩
  have hm : AEMeasurable (fun x => ENNReal.ofReal (u x^2)) radialMeasure :=
    (((hu.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable.ennreal_ofReal
  have hx : ∀ᵐ x ∂radialMeasure, x ∈ Ioo (0:ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  rw [radialLaw,integral_withDensity_eq_integral_toReal_smul₀ hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  let c := exp ((S+T)*E₀)/(u r*u s)
  have eqn : (fun x => (ENNReal.ofReal (u x^2)).toReal •
      (intrinsicHeatDensity b S E₀ u (r,x)*intrinsicHeatDensity b T E₀ u (x,s))) =ᵐ[radialMeasure]
      fun x => c*(chargedSpectralKernel b S (r,x)*chargedSpectralKernel b T (x,s)) := by
    filter_upwards [hx] with x hpX
    simp only [c,intrinsicHeatDensity,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,add_mul,exp_add]
    field_simp [(hp x hpX).ne']
  rw [integral_congr_ae eqn,integral_const_mul,H]
  dsimp [c,intrinsicHeatDensity]; ring

end UV.MovingChargedDepth
