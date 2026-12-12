import UV.SwitchedFinishWindow

/-! A single radial envelope for all returns. Outside the short,
comparable-depth region it pays the inverse minimum depth. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

open UV.ContinueCollarHSIdentity UV.OpticalCurrentCone
open private prepared_weight_measure prepared_weight_measurable preparedWeight from UV.NeutralTipGroundKernel

private theorem inverse_four :
    Integrable (fun r:ℝ => r⁻¹^4) (quarticRadiusLaw neutralChargeDensity) := by
  rw [prepared_weight_measure]
  apply (integrable_withDensity_iff_integrable_smul' prepared_weight_measurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  letI : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
  obtain ⟨_,_,_,⟨D,_,bd⟩,_⟩ := neutral_density_data
  apply (integrable_const D).mono'
    (prepared_weight_measurable.ennreal_toReal.aestronglyMeasurable.smul ((measurable_id.inv.pow_const 4).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have h := bd r hr.1
  simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem hr,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (neutralProfile r))] at h
  rw [smul_eq_mul,preparedWeight,ENNReal.toReal_ofReal (by positivity),Real.norm_of_nonneg (by positivity)]
  have hp := hr.1
  rw [id_eq, show r^4*neutralProfile r^2*r⁻¹^4=neutralProfile r^2 by field_simp]
  exact h

variable {T d κ m : ℝ}

private theorem last_integrable (hT : 0<T) :
    Integrable (fun q: ReturnTimes × RadialHistory T => (q.2.val q.1.2)⁻¹^4)
      ((returnTimeLaw T).prod (neutralContinuousRadialLaw hT)) := by
  letI := neutral_continuous_radial_probability hT
  have h : Continuous (fun q : ReturnTimes × RadialHistory T => q.2.val q.1.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.snd)
  have m (s : ℝ) : Measurable (fun p:RadialHistory T => p.val s) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [integrable_prod_iff ((h.measurable.inv.pow_const 4).aestronglyMeasurable)]
  constructor
  · apply ae_of_all
    intro s
    have i := inverse_four
    rw [←neutral_continuous_radial_marginal hT s.2] at i
    exact (integrable_map_measure ((measurable_id.inv.pow_const 4).aestronglyMeasurable) (m s.2).aemeasurable).mp i
  · apply (integrable_const (∫ r:ℝ,‖r⁻¹^4‖ ∂quarticRadiusLaw neutralChargeDensity)).congr
    apply ae_of_all
    intro s
    rw [←neutral_continuous_radial_marginal hT s.2]
    exact integral_map (m s.2).aemeasurable ((measurable_id.inv.pow_const 4).norm.aestronglyMeasurable)


def Controlled (s t : ℝ) (p:RadialHistory T) (R:ℝ) :=
  let b := min (p.val s) (p.val t)
  1≤R ∧ switchAction s t p≤R ∧ radialRatio s t p≤R ∧
  (b⁻¹ ≤ R ∨ (t-s≤b^5 ∧ p.val s ≤2*b ∧ p.val t ≤2*b))

set_option maxHeartbeats 1400000 in
private theorem radial_control {s t:ℝ} (slab:(s,t)∈returnTimes T) (p:RadialHistory T)
    (wall:∀ v∈Icc 0 T,p.val v≤1) (n:ℕ)
    (i₁:IntegrableOn (fun v=>radialRatio s v p^(n+5)) (Icc 0 T))
    (i₂:IntegrableOn (fun v=>radialRatio t v p^(n+5)) (Icc 0 T)) :
    ∃ R:ℝ,Controlled s t p R ∧
      R^n ≤ 1+(512*switchAction s t p)^n + radialRatio s t p^n +
        2*excursion (n+5) s p + 2*excursion (n+5) t p := by
  obtain ⟨hs,ht⟩ := switch_times slab
  change s∈Icc 0 T at hs
  change t∈Icc 0 T at ht
  have st : s<t := slab.2.1
  let b := min (p.val s) (p.val t)
  have hb : 0<b := lt_min (p.property _ hs) (p.property _ ht)
  have cap : b≤1 := (min_le_left _ _).trans (wall s hs)
  let D := 1+(512*switchAction s t p)^n+radialRatio s t p^n+
    2*excursion (n+5) s p+2*excursion (n+5) t p
  have na := action_nn s t p
  have nd := excursion_nn (n+5) s p
  have ne := excursion_nn (n+5) t p
  have nr := radial_ratio_nonneg s t p
  let M := max 1 (max (512*switchAction s t p) (radialRatio s t p))
  have above : 1≤M ∧ switchAction s t p ≤ M ∧ radialRatio s t p ≤ M :=
    ⟨le_max_left ..,le_max_of_le_right (le_max_of_le_left (by linarith)),
      le_max_of_le_right (le_max_right ..)⟩
  have budget : M^n ≤ D := by
    unfold M D
    rcases le_total (512*switchAction s t p) (radialRatio s t p) with h|h
    · rw [max_eq_right h]
      rcases le_total 1 (radialRatio s t p) with r|r
      · rw [max_eq_right r];linarith [pow_nonneg (by positivity : 0≤512*switchAction s t p) n]
      · rw [max_eq_left r,one_pow];linarith [pow_nonneg (by positivity : 0≤512*switchAction s t p) n,pow_nonneg nr n]
    · rw [max_eq_left h]
      rcases le_total 1 (512*switchAction s t p) with r|r
      · rw [max_eq_right r];linarith [pow_nonneg nr n]
      · rw [max_eq_left r,one_pow];linarith [pow_nonneg (by positivity : 0≤512*switchAction s t p) n,pow_nonneg nr n]
  by_cases good : t-s≤b^5 ∧ p.val s≤2*b ∧ p.val t≤2*b
  · exact ⟨M,⟨above.1,above.2.1,above.2.2,.inr good⟩,budget⟩
  rcases le_total b⁻¹ M with h|h
  · exact ⟨M,⟨above.1,above.2.1,above.2.2,.inl h⟩,budget⟩
  refine ⟨b⁻¹,⟨above.1.trans h,above.2.1.trans h,above.2.2.trans h,.inl le_rfl⟩,?_⟩
  rcases le_total (b^5) (t-s) with long|short
  · rcases le_total (p.val s) (p.val t) with small|small
    · have k := window_budget p hb cap (min_eq_left small).symm hs.1 ht.2
        (a:=s) (c:=s+b^5) le_rfl (by linarith) (by ring)
        (fun v hv=>by rw [abs_of_nonneg (sub_nonneg.mpr hv.1)];linarith [hv.2]) n i₁
      linarith only [k,ne,pow_nonneg nr n]
    · have k := window_budget p hb cap (min_eq_right small).symm hs.1 ht.2
        (a:=t-b^5) (c:=t) (by linarith) le_rfl (by ring)
        (fun v hv=>by rw [abs_of_nonpos (sub_nonpos.mpr hv.2)];linarith [hv.1]) n i₂
      linarith only [k,nd,pow_nonneg nr n]
  · have large : b⁻¹ ≤ radialRatio s t p := by
      rcases le_total (p.val s) (p.val t) with small|small
      · exact gapRatio p hb cap (min_eq_left small).symm (by rw [abs_of_pos (sub_pos.mpr st)];exact short)
          (lt_of_not_ge fun e=>good ⟨short,small.trans e,e⟩)
      · rw [radial_ratio_symm]
        exact gapRatio p hb cap (min_eq_right small).symm
          (by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr st)];exact short)
          (lt_of_not_ge fun e=>good ⟨short,e,small.trans e⟩)
    exact (pow_le_pow_left₀ (by positivity) (large.trans above.2.2) n).trans budget

set_option maxHeartbeats 1100000 in
theorem radial_majorant (hT : 0<T) {a : ℝ} (ha : 0<a) (n:ℕ) :
    ∃ B:SwitchRadial T→ℝ, Integrable B (switchLaw hT) ∧
    ∀ᵐ q ∂switchLaw hT, q.1∈returnTimes T ∧ (∀ v∈Icc 0 T,q.2.val v≤1) ∧
    ∃ R:ℝ,Controlled q.1.1 q.1.2 q.2 R ∧ (q.2.val q.1.2)⁻¹^2 * (R^2)^n *
      exp (-(a*switchAction q.1.1 q.1.2 q.2)) ≤ B q := by
  letI := neutral_continuous_radial_probability hT
  let N := 2*n*2
  let K := 1+512^N*((N.factorial : ℝ)/a^N)
  let B (q:SwitchRadial T) := ((q.2.val q.1.2)⁻¹^4 + K) + radialRatio q.1.1 q.1.2 q.2^N +
     2*excursion (N+5) q.1.1 q.2+2*excursion (N+5) q.1.2 q.2
  have inc := (switch_increments hT (N+5)).2
  obtain ⟨is,as⟩ := inc _ measurable_fst (fun _ h=>(switch_times h).1)
  obtain ⟨it,at'⟩ := inc _ measurable_snd (fun _ h=>(switch_times h).2)
  have j : Integrable (fun q:SwitchRadial T=>(q.2.val q.1.2)⁻¹^4) (switchLaw hT) := last_integrable hT
  refine ⟨B,((((j.add (integrable_const K)).add (switch_increments hT N).1).add
    (is.const_mul 2)).add (it.const_mul 2)),?_⟩
  have tr : ∀ᵐ x ∂returnTimeLaw T,x∈returnTimes T := ae_restrict_mem (return_times_meas T)
  unfold switchLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae tr,
    Measure.quasiMeasurePreserving_snd.ae (neutral_continuous_radial_wall hT),as,at'] with q slab wall i₁ i₂
  obtain ⟨R,ok,bd⟩ := radial_control slab q.2 wall N i₁ i₂
  refine ⟨slab,wall,R,ok,?_⟩
  let A := switchAction q.1.1 q.1.2 q.2
  let u := q.2.val q.1.2
  let x := radialRatio q.1.1 q.1.2 q.2
  let y := excursion (N+5) q.1.1 q.2
  let z := excursion (N+5) q.1.2 q.2
  have px : 0≤x := radial_ratio_nonneg ..
  have py : 0≤y := excursion_nn ..
  have pz : 0≤z := excursion_nn ..
  have pa : 0≤A := action_nn ..
  let e := exp (-(a*A))
  have he : 0≤e := (exp_pos _).le
  have es : e≤1 := exp_le_one_iff.mpr (by nlinarith)
  have h : u⁻¹^2 * (R^2)^n ≤ u⁻¹^4 + R^N := by
    unfold N;rw [pow_mul,pow_mul]
    nlinarith only [sq_nonneg (u⁻¹^2-(R^2)^n),sq_nonneg (u⁻¹^2),sq_nonneg ((R^2)^n)]
  change R^N ≤ 1+(512*A)^N+x^N+2*y+2*z at bd
  rw [mul_pow] at bd
  have j₂ := (mul_le_mul_of_nonneg_right (h.trans (add_le_add_left bd _)) he)
  have small := mul_le_of_le_one_right
    (by positivity : 0≤u⁻¹^4+1+x^N+2*y+2*z) es
  have big := mul_le_mul_of_nonneg_left (UV.pow_mul_exp_neg_le ha pa N)
    (by positivity : (0:ℝ)≤512^N)
  change u⁻¹^2*(R^2)^n*e ≤ u⁻¹^4 + (1+512^N*((N.factorial:ℝ)/a^N))+x^N+2*y+2*z
  unfold e at *
  linarith only [j₂,small,big]

end UV.ClosedReturn
