import UV.ChargedRadialLowest
import UV.HeatLinkGroundComparison

/-! The lowest charged mode on the quartic collar is strictly positive
throughout its interior. Positivity follows from the explicit Green
kernel, including at a multiply attained largest eigenvalue. -/

noncomputable section
open MeasureTheory Real Set Filter
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped Topology ENNReal
namespace UV.CollarEigenmode
private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,Real.volume_Ioc]⟩

theorem green_strict {c r s : ℝ} (hc : 0<c) (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    0 < collarGreenKernel c r s := by
  let u := max r s
  have hu : 0<u := hr.1.trans_le (le_max_left ..)
  have h1 : u<1 := max_lt hr.2 hs.2
  have hpow : u^3<1 := pow_lt_one₀ hu.le h1 (by decide)
  have hcs : c<c/u^3 := (lt_div_iff₀ (pow_pos hu 3)).mpr (mul_lt_of_lt_one_right hc hpow)
  have he : exp (2*c)*exp (-c/u^3) < exp (c/u^3) := by
    rw [←exp_add,exp_lt_exp,neg_div]; linarith
  have hR : 0<rightSolution c u := by
    unfold rightSolution barrier
    rw [neg_neg]
    nlinarith only [mul_lt_mul_of_pos_left he (sq_pos_of_pos hu)]
  rw [collarGreenKernel,if_pos ⟨⟨hr.1,hr.2.le⟩,⟨hs.1,hs.2.le⟩⟩]
  exact div_pos (mul_pos (barrier_pos (lt_min hr.1 hs.1)) hR) (by positivity)

private theorem kernel_nonneg {c : ℝ} (hc : 0<c) (r s : ℝ) : 0≤collarGreenKernel c r s := by
  unfold collarGreenKernel
  split_ifs with h
  · exact (green_bounds hc h.1 h.2).1
  · rfl

private theorem row_integrable {c : ℝ} (hc : 0<c) (f : RealRadialL2) (r : ℝ) :
    Integrable (fun s => collarGreenKernel c r s*f s) radialMeasure := by
  apply (((Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞)≤2)).norm.const_mul ((6*c)⁻¹)).mono'
    ((((collarGreenKernel_measurable c).comp (measurable_const.prodMk measurable_id)).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
  exact ae_of_all _ fun s => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right (collarGreenKernel_bound hc r s) (norm_nonneg _))

/-- A nonnegative, nonzero radial source has a strictly positive Green
response at each interior point, even if it vanishes on an interval. -/
theorem green_response_strict {c : ℝ} (hc : 0<c) {f : RealRadialL2} (hf : f≠0)
    (hn : ∀ᵐ s ∂radialMeasure, 0≤f s) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : 0<greenResponse c f r := by
  have hnn := hn.mono (fun s hs => mul_nonneg (kernel_nonneg hc r s) hs)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (row_integrable hc f r)).mp he.symm
  apply hf
  apply Lp.ext
  have hmem : ∀ᵐ s ∂radialMeasure, s∈Ioo (0:ℝ) 1 := by
    rw [radial_measure_eq_open]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hz,hmem,Lp.coeFn_zero ℝ 2 radialMeasure] with s hs hm hzero
  change collarGreenKernel c r s*f s=0 at hs
  simpa only [hzero,Pi.zero_apply] using (mul_eq_zero.mp hs).resolve_left (green_strict hc hr hm).ne'

private theorem top_absolute {c : ℝ} (hc : 0<c) {f : RealRadialL2}
    (hTop : 0<‖greenOperator hc‖) (he : greenOperator hc f = ‖greenOperator hc‖ • f) :
    ∃ w : RealRadialL2, ‖w‖=‖f‖ ∧ (∀ᵐ r ∂radialMeasure, w r=‖f r‖) ∧
      greenOperator hc w = ‖greenOperator hc‖ • w := by
  let T := greenOperator hc
  let radius := ‖T‖
  let w := (Lp.memLp f).norm.toLp (fun r => ‖f r‖)
  have hw : ∀ᵐ r ∂radialMeasure, w r=‖f r‖ := MemLp.coeFn_toLp _
  have hwn : ‖w‖=‖f‖ := by
    change ‖(Lp.memLp f).norm.toLp _‖ = _
    rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_norm]
  have habs (r) : ‖greenResponse c f r‖ ≤ greenResponse c w r := by
    apply (norm_integral_le_integral_norm (fun s => collarGreenKernel c r s*f s)).trans_eq
    apply integral_congr_ae
    filter_upwards [hw] with s hs
    rw [norm_mul,Real.norm_of_nonneg (kernel_nonneg hc r s),hs]
  have hle : ∀ᵐ r ∂radialMeasure, (radius • w) r ≤ T w r ∧ 0≤(radius • w) r := by
    filter_upwards [hw,greenOperator_coe hc f,greenOperator_coe hc w,
      Lp.coeFn_smul radius f,Lp.coeFn_smul radius w] with r hr hF hW hSf hSw
    change T f r=greenResponse c f r at hF
    rw [he] at hF
    change (radius • f) r=radius*f r at hSf
    change (radius • w) r=radius*w r at hSw
    change T w r=greenResponse c w r at hW
    rw [hSw,hr,hW]
    refine ⟨?_,mul_nonneg hTop.le (norm_nonneg _)⟩
    have h := habs r
    rwa [←hF,hSf,norm_mul,Real.norm_of_nonneg hTop.le] at h
  have hsqInt (v : RealRadialL2) : Integrable (fun r => v r^2) radialMeasure :=
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable v).aestronglyMeasurable).mp (Lp.memLp v)
  have hsq := hle.mono (fun r h => pow_le_pow_left₀ h.2 h.1 2)
  have hnorm : ‖T w‖≤‖radius • w‖ := by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg T : 0≤radius)]; exact T.le_opNorm w
  have heq := (integral_eq_iff_of_ae_le (hsqInt (radius • w)) (hsqInt (T w)) hsq).mp
    (le_antisymm (integral_mono_ae (hsqInt _) (hsqInt _) hsq) (by
      rw [radial_norm (T w) _ (ae_of_all _ fun _ => rfl),radial_norm (radius • w) _ (ae_of_all _ fun _ => rfl)]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2))
  refine ⟨w,hwn,hw,Lp.ext ?_⟩
  filter_upwards [heq,hle] with r hr h
  change (radius • w) r^2=(T w r)^2 at hr
  nlinarith [h.1,h.2]

theorem lowest_positive_green_mode {c : ℝ} (hc : 0<c) :
    let E := ‖greenOperator hc‖⁻¹
    ∃ (w : RealRadialL2) (u g : ℝ → ℝ), ‖w‖ = 1 ∧ greenOperator hc w = ‖greenOperator hc‖ • w ∧
      (∀ᵐ r ∂radialMeasure, w r = u r) ∧ Continuous u ∧
      NormalizedDirichletMode (3*c) E u g ∧ ∀ r∈Ioo (0:ℝ) 1, 0<u r := by
  obtain ⟨f,hf,hTop,he⟩ := lowest_green_vector hc
  obtain ⟨w,hw,habs,hew⟩ := top_absolute hc hTop he
  have hn := hw.trans hf
  have hne : w≠0 := norm_pos_iff.mp (hn.symm ▸ zero_lt_one)
  obtain ⟨u,g,hC,h0,h1,hco,hu,hg⟩ := greenOperator_classical_mode hc hTop.ne' w hew
  have hrep : (fun r => ‖greenOperator hc‖*u r) =ᵐ[radialMeasure] greenResponse c w := by
    filter_upwards [hco,greenOperator_coe hc w,Lp.coeFn_smul ‖greenOperator hc‖ w] with r hr hw' hs
    rw [hew,hs,Pi.smul_apply,smul_eq_mul,hr] at hw'
    exact hw'
  have hpoint := Measure.eqOn_Ioc_of_ae_eq volume hrep (continuous_const.mul hC).continuousOn (greenResponse_continuous hc w).continuousOn
  refine ⟨w,u,g,hn,hew,hco,hC,⟨hC.continuousOn,h0,h1,hu,hg,by rw [radial_norm w u hco,hn,one_pow]⟩,?_⟩
  intro r hr
  have hp := green_response_strict hc hne (habs.mono fun r h => h.symm ▸ norm_nonneg _) hr
  rw [←hpoint ⟨hr.1,hr.2.le⟩] at hp
  exact (mul_pos_iff_of_pos_left hTop).mp hp

theorem lowest_positive_mode {c : ℝ} (hc : 0<c) :
    let E := ‖greenOperator hc‖⁻¹
    ∃ u g : ℝ → ℝ, NormalizedDirichletMode (3*c) E u g ∧ ∀ r∈Ioo (0:ℝ) 1, 0<u r := by
  obtain ⟨_,u,g,_,_,_,_,hm,hp⟩ := lowest_positive_green_mode hc
  exact ⟨u,g,hm,hp⟩

end UV.CollarEigenmode
