import UV.ClosedFinishUpper
/-! Finiteness of the neutral two-hop return and its squared readout on
the full ordered simplex, including arbitrarily short dwell times. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

open UV.ContinueCollarHSIdentity UV.OpticalCurrentCone
open private heat_pair_bound from UV.ClosedFinishUpper
open private prepared_weight_measure prepared_weight_measurable preparedWeight from UV.NeutralTipGroundKernel

private theorem inverse_square :
    Integrable (fun r:ℝ => r⁻¹^2) (quarticRadiusLaw neutralChargeDensity) := by
  rw [prepared_weight_measure]
  apply (integrable_withDensity_iff_integrable_smul' prepared_weight_measurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  letI : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
  obtain ⟨_,_,_,⟨D,_,bd⟩,_⟩ := neutral_density_data
  apply (integrable_const D).mono'
    (prepared_weight_measurable.ennreal_toReal.aestronglyMeasurable.smul ((measurable_id.inv.pow_const 2).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have h := bd r hr.1
  simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem hr,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (neutralProfile r))] at h
  rw [smul_eq_mul,preparedWeight,ENNReal.toReal_ofReal (by positivity),Real.norm_of_nonneg (by positivity)]
  have hp := hr.1
  rw [id_eq, show r^4*neutralProfile r^2*r⁻¹^2=r^2*neutralProfile r^2 by field_simp]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hp.le hr.2)).trans h

variable {T d κ m : ℝ}

private theorem last_integrable (hT : 0<T) :
    Integrable (fun q: ReturnTimes × RadialHistory T => (q.2.val q.1.2)⁻¹^2)
      ((returnTimeLaw T).prod (neutralContinuousRadialLaw hT)) := by
  letI := neutral_continuous_radial_probability hT
  have h : Continuous (fun q : ReturnTimes × RadialHistory T => q.2.val q.1.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.snd)
  have m (s : ℝ) : Measurable (fun p:RadialHistory T => p.val s) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [integrable_prod_iff ((h.measurable.inv.pow_const 2).aestronglyMeasurable)]
  constructor
  · apply ae_of_all
    intro s
    have i := inverse_square
    rw [←neutral_continuous_radial_marginal hT s.2] at i
    exact (integrable_map_measure ((measurable_id.inv.pow_const 2).aestronglyMeasurable) (m s.2).aemeasurable).mp i
  · apply (integrable_const (∫ r:ℝ,‖r⁻¹^2‖ ∂quarticRadiusLaw neutralChargeDensity)).congr
    apply ae_of_all
    intro s
    rw [←neutral_continuous_radial_marginal hT s.2]
    exact integral_map (m s.2).aemeasurable ((measurable_id.inv.pow_const 2).norm.aestronglyMeasurable)

private theorem spatial_integrable (hd : 0<d) (hk : 0<κ) :
    let G := orderedHopWindingGaussian (32*κ)⁻¹ (2*π/d) 0
    Integrable (fun q:ReturnMarks => G q.1 * exp (-(‖q.2.2‖^2/(8*κ))))
      (Measure.count.prod ((returnCellLaw d).prod volume)) := by
  intro G
  have iG : Integrable G Measure.count := integrable_count_iff.mpr (by
    exact (orderedHop_winding_summable (by positivity : 0<(32*κ)⁻¹) (by positivity : 0<2*π/d) 0).congr
      (fun k => (Real.norm_of_nonneg (show 0≤G k from (exp_pos _).le)).symm))
  have iH : Integrable (fun z:Spatial => exp (-(‖z‖^2/(8*κ)))) := by
    have i := (UV.integrable_real_degree_gaussian (μ:=(volume : Measure Spatial))
      (show 0<(8*κ)⁻¹ by positivity) (show (0:ℝ)≤0 by norm_num)).const_mul (1/2:ℝ)
    simp only [rpow_zero,one_add_one_eq_two] at i
    apply i.congr
    exact ae_of_all _ (fun _ => by dsimp only;rw [div_eq_mul_inv _ (8*κ),mul_comm _ (8*κ)⁻¹];ring)
  simpa only [one_mul] using iG.mul_prod ((integrable_const (μ:=returnCellLaw d) (1:ℝ)).mul_prod iH)

theorem history_support (hT : 0<T) (d : ℝ) :
    ∀ᵐ q ∂returnBase hT d,q.1.1∈returnTimes T ∧ firstR q∈Ioc (0:ℝ) 1 ∧ lastR q∈Ioc (0:ℝ) 1 := by
  letI := neutral_continuous_radial_probability hT
  have h : ∀ᵐ p ∂(returnTimeLaw T).prod (neutralContinuousRadialLaw hT),
      p.1∈returnTimes T ∧ ∀ t∈Icc 0 T,p.2.val t ≤ 1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (return_times_meas T))).and
      (Measure.quasiMeasurePreserving_snd.ae (neutral_continuous_radial_wall hT))
  unfold returnBase
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hh
  obtain ⟨⟨a,b,c⟩,w⟩ := hh
  have m (x) (hx:x∈Icc 0 T) : q.1.2.val x∈Ioc (0:ℝ) 1 :=
    ⟨q.1.2.property x hx,w x hx⟩
  exact ⟨⟨a,b,c⟩,m _ ⟨a.le,(b.trans c).le⟩,m _ ⟨(a.trans b).le,c.le⟩⟩

set_option maxHeartbeats 700000 in
private theorem all_marks (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    (F : ReturnHistory T→ℝ) (mF : Measurable F)
    (bd : ∀ q,0≤firstR q → 0≤lastR q → ‖F q‖ ≤ (1+‖firstLift q‖+‖lastLift d q‖)^2) :
    Integrable (fun q => returnWeight κ m d q * F q) (returnBase hT d) := by
  let c := (32*κ)⁻¹
  let K := ((4*π*κ)^(3/2:ℝ))⁻¹
  let G := ((2:ℕ).factorial:ℝ)/c^2*exp (2*c)
  have i := ((last_integrable hT).mul_prod (spatial_integrable hd hk)).const_mul (K^2*G)
  apply i.mono' (((return_weight_measurable κ m d).mul mF).aestronglyMeasurable)
  filter_upwards [history_support hT d] with q hq
  rw [norm_mul,Real.norm_of_nonneg (return_weight_nonneg ..)]
  apply (mul_le_mul_of_nonneg_left (bd q hq.2.1.1.le hq.2.2.1.le) (return_weight_nonneg ..)).trans
  have t := heat_pair_bound hk hq.2.1 hq.2.2 q.2.2.2 (orderedHopLattice (2*π/d) q.2.1)
  simp only [orderedHopWindingGaussian,sub_zero]
  apply le_trans _ t
  let s := q.1.1.2-q.1.1.1
  have a : exp (-(2*m*s)) ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hq.1.2.1.le)))
  rw [returnWeight,mul_comm _ ((1+_+_)^2),←mul_assoc,←mul_assoc]
  unfold lastLift firstLift
  gcongr <;> try (unfold twoBandDisplacementDensity; positivity)
  exact mul_le_of_le_one_right (sq_nonneg _) a

theorem return_finite (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m) :
    IsFiniteMeasure (returnLaw hT d κ m) := by
  have i := all_marks hT hd hk hm (fun _ => 1) measurable_const (fun q _ _ => by
    rw [norm_one];exact one_le_pow₀ (by linarith [norm_nonneg (firstLift q),norm_nonneg (lastLift d q)]))
  simp only [mul_one] at i
  exact isFiniteMeasure_withDensity_ofReal i.hasFiniteIntegral

theorem return_readout_square (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    (b : TransverseMode d) :
    Integrable (fun q => returnReadout hT b q^2) (returnLaw hT d κ m) := by
  apply (integrable_withDensity_iff_integrable_smul'
    (return_weight_measurable _ _ _).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (return_weight_nonneg ..)]
  apply all_marks hT hd hk hm _ (return_readout_measurable hT b |>.pow_const 2)
  intro q hr hu
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((readout_bound hT b q hr hu).trans
    (by linarith)) 2

end UV.ClosedReturn
