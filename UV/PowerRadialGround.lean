import UV.ChargedPositiveLowest
import UV.CompletionWeightedRadialGround
import UV.CompletionWeightedRadialFormCore

/-! Strict positivity of the normalized lowest charged mode for a radial
metric with divergent optical length. The kernel, its compact inverse and
the ground state all use the same metric. -/
noncomputable section
open MeasureTheory Real Set Filter UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped Topology ENNReal
namespace UV.WeightedRadial
private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,Real.volume_Ioc]⟩

private def response (F : ℝ → ℝ) (c : ℝ) (v : RealRadialL2) (r : ℝ) :=
  ∫ s, weightedGreen F c r s * v s ∂radialMeasure

variable (F : ℝ → ℝ) (hF : Continuous F) (hpos : ∀ r : ℝ, 0 < r → 0 < F r)
  {c B : ℝ} (hc : 0<c) (hB : 0≤B) (bound : ∀ r ∈ Ioc (0:ℝ) 1, F r ≤ B)
include hF hpos hc hB bound

private theorem row_integrable (f : RealRadialL2) (r : ℝ) :
    Integrable (fun s => weightedGreen F c r s*f s) radialMeasure := by
  apply (((Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞)≤2)).norm.const_mul (B*(2*c)⁻¹)).mono'
    ((((weightedGreen_measurable F hF hpos c).comp (measurable_const.prodMk measurable_id)).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
  exact ae_of_all _ fun s => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right (weightedGreen_bound F hpos hc hB bound r s) (norm_nonneg _))

/-- A nonnegative, nonzero radial source has a strictly positive Green
response at each interior point, even if it vanishes on an interval. -/
theorem green_response_strict {f : RealRadialL2} (hf : f≠0)
    (hn : ∀ᵐ s ∂radialMeasure, 0≤f s) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : 0<response F c f r := by
  have hnn := hn.mono (fun s hs => mul_nonneg (weightedGreen_nonneg F hpos hc r s) hs)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (row_integrable F hF hpos hc hB bound f r)).mp he.symm
  apply hf
  apply Lp.ext
  have hmem : ∀ᵐ s ∂radialMeasure, s∈Ioo (0:ℝ) 1 := by
    rw [radial_measure_eq_open]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hz,hmem,Lp.coeFn_zero ℝ 2 radialMeasure] with s hs hm hzero
  change weightedGreen F c r s*f s=0 at hs
  simpa only [hzero,Pi.zero_apply] using (mul_eq_zero.mp hs).resolve_left (weightedGreen_pos F hF hpos hc hr hm).ne'

private theorem top_absolute {f : RealRadialL2}
    (hTop : 0<‖weightedGreenOperator F hF hpos hc hB bound‖) (he : weightedGreenOperator F hF hpos hc hB bound f = ‖weightedGreenOperator F hF hpos hc hB bound‖ • f) :
    ∃ w : RealRadialL2, ‖w‖=‖f‖ ∧ (∀ᵐ r ∂radialMeasure, w r=‖f r‖) ∧
      weightedGreenOperator F hF hpos hc hB bound w = ‖weightedGreenOperator F hF hpos hc hB bound‖ • w := by
  let T := weightedGreenOperator F hF hpos hc hB bound
  let radius := ‖T‖
  let w := (Lp.memLp f).norm.toLp (fun r => ‖f r‖)
  have hw : ∀ᵐ r ∂radialMeasure, w r=‖f r‖ := MemLp.coeFn_toLp _
  have hwn : ‖w‖=‖f‖ := by
    change ‖(Lp.memLp f).norm.toLp _‖ = _
    rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_norm]
  have habs (r) : ‖response F c f r‖ ≤ response F c w r := by
    apply (norm_integral_le_integral_norm (fun s => weightedGreen F c r s*f s)).trans_eq
    apply integral_congr_ae
    filter_upwards [hw] with s hs
    rw [norm_mul,Real.norm_of_nonneg (weightedGreen_nonneg F hpos hc r s),hs]
  have hle : ∀ᵐ r ∂radialMeasure, (radius • w) r ≤ T w r ∧ 0≤(radius • w) r := by
    filter_upwards [hw,weightedGreenOperator_coe F hF hpos hc hB bound f,weightedGreenOperator_coe F hF hpos hc hB bound w,
      Lp.coeFn_smul radius f,Lp.coeFn_smul radius w] with r hr hF hW hSf hSw
    change T f r=response F c f r at hF
    rw [he] at hF
    change (radius • f) r=radius*f r at hSf
    change (radius • w) r=radius*w r at hSw
    change T w r=response F c w r at hW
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
      rw [UV.CollarEigenmode.radial_norm (T w) _ (ae_of_all _ fun _ => rfl),UV.CollarEigenmode.radial_norm (radius • w) _ (ae_of_all _ fun _ => rfl)]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2))
  refine ⟨w,hwn,hw,Lp.ext ?_⟩
  filter_upwards [heq,hle] with r hr h
  change (radius • w) r^2=(T w r)^2 at hr
  nlinarith [h.1,h.2]


/-- A normalized classical representative for the lowest Friedrichs energy.
The Rayleigh lower bound is over the full inverse domain. -/
theorem positive_ground_flux (hF1 : ContDiffOn ℝ 1 F (Ioo (0:ℝ) 1))
    (tip : Tendsto (profileClock F) (𝓝[>] (0:ℝ)) atTop) :
    let T := weightedGreenOperator F hF hpos hc hB bound
    let H := weightedRadialOperator F hF hF1 hpos hc hB bound
    ∃ ψ η : ℝ → ℝ, Continuous ψ ∧ ψ 0=0 ∧ ψ 1=0 ∧
      (∀ r ∈ Ioo (0:ℝ) 1, 0<ψ r) ∧ (∫ r, F r * ψ r ^ 2 ∂radialMeasure)=1 ∧
      (∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt ψ ((F r)⁻¹ * η r) r) ∧
      (∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt η ((c^2*(F r)⁻¹-‖T‖⁻¹*F r)*ψ r) r) ∧
      (∃ w : H.domain, ‖(w : RealRadialL2)‖=1 ∧ H w=‖T‖⁻¹ • (w:RealRadialL2) ∧
        ∀ᵐ r ∂radialMeasure, (w : RealRadialL2) r = sqrt (F r) * ψ r) ∧
      ∀ w : H.domain, ‖T‖⁻¹ * ‖(w:RealRadialL2)‖^2 ≤ inner ℝ (H w) (w:RealRadialL2) := by
  intro T H
  have top : 0<‖T‖ := weightedGreen_norm_pos F hF hF1 hpos hc hB bound
  obtain ⟨e,he,v,hv,hTv⟩ := compact_symmetric_eigenvector T
    (weightedGreenOperator_compact_symmetric F hF hpos hc hB bound).1
    (weightedGreenOperator_compact_symmetric F hF hpos hc hB bound).2 (norm_pos_iff.mp top)
  have ep := weightedGreen_eigenvalue_pos F hF hF1 hpos hc hB bound tip hv hTv
  rw [abs_of_pos ep] at he
  subst e
  let v₁ := ‖v‖⁻¹ • v
  have norm₁ : ‖v₁‖=1 := by simp [v₁,norm_smul,hv]
  have eq₁ : T v₁=‖T‖ • v₁ := by simp only [v₁,map_smul,hTv,smul_comm ‖v‖⁻¹]
  obtain ⟨w,hw,habs,hTw⟩ := top_absolute F hF hpos hc hB bound top eq₁
  have wn := hw.trans norm₁
  have nonzero : w≠0 := norm_pos_iff.mp (wn.symm ▸ zero_lt_one)
  obtain ⟨ψ,η,hC,h0,h1,rep,dψ,dη⟩ := weightedGreen_classical_eigenmode F hF hpos hc hB bound tip top.ne' w hTw
  have co := weightedGreenOperator_original_coe F hF hpos hc hB bound w
  have ident : (fun r => ‖T‖*ψ r) =ᵐ[radialMeasure] originalGreenResponse F c w := by
    filter_upwards [co,rep,Lp.coeFn_smul ‖T‖ w,ae_restrict_mem measurableSet_Ioc] with r h hr hs hm
    rw [hTw,hs,Pi.smul_apply,smul_eq_mul,hr] at h
    apply mul_left_cancel₀ (sqrt_pos.mpr (hpos r hm.1)).ne'
    calc _ = ‖T‖*(sqrt (F r)*ψ r) := by ring
         _ = _ := h
  have eqOn := Measure.eqOn_Ioc_of_ae_eq volume ident (continuous_const.mul hC).continuousOn
    (originalGreenResponse_continuous F hF hpos hc tip w).continuousOn
  have mem := UV.ExpandedRadialOperator.eigenvector_mem_domain T
    (weightedGreenOperator_injective F hF hF1 hpos hc hB bound) top.ne' hTw
  refine ⟨ψ,η,hC,h0,h1,?_,?_,dψ,dη,⟨⟨w,mem⟩,wn,?_,rep⟩,
    weightedRadialOperator_rayleigh_lower F hF hF1 hpos hc hB bound tip⟩
  · intro r hr
    have pos := green_response_strict F hF hpos hc hB bound nonzero (habs.mono fun r h => h.symm ▸ norm_nonneg _) hr
    have link : response F c w r = sqrt (F r)*originalGreenResponse F c w r := by
      rw [response,originalGreenResponse,←integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun s => by dsimp only; rw [weightedGreen_conjugate]; ring
    rw [link,←eqOn ⟨hr.1,hr.2.le⟩] at pos
    exact (mul_pos_iff_of_pos_left top).mp ((mul_pos_iff_of_pos_left (sqrt_pos.mpr (hpos r hr.1))).mp pos)
  · have id := weighted_representative_norm_sq F ψ hpos w rep
    simpa only [wn,one_pow] using id.symm
  · exact UV.ExpandedRadialOperator.inverse_eigenvector T
      (weightedGreenOperator_injective F hF hF1 hpos hc hB bound) top.ne' hTw mem

end UV.WeightedRadial
