import UV.CriticalWilsonJointJensen

/-! Every positive exponential moment of the common absolute Fourier envelope is finite. The argument does not require independence between the probe and the Wilson observable. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.JointSource

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
open UV.ResumeCurvatureRawBounds UV.ContinueCurvatureGaussian UV.HeatLinkProbe
local notation "Slot" => ModeSlot 4

theorem weighted_signal : Signal chordSize := by
  refine ⟨chordSize_meas,fun r => ?_⟩
  simp only [abs_of_nonneg (zero_le_one.trans (chordSize_one _))]
  simp only [chordSize,mul_add,mul_one,exp_add]
  apply Integrable.const_mul
  let c := r * (1 + ∑' i, slotWeight i)
  let f (i : Slot) (X : Sample) := slotWeight i * exp (c*|X i|)
  have hn (i : Slot) (X : Sample) : 0 ≤ f i X :=
    mul_nonneg (slot_nonneg i) (exp_pos _).le
  have hf : Integrable (fun x : ℝ => exp (c*|x|)) sourceGaussianBase :=
    gaussian_exp_abs (v:=1/2) (L:=id) measurable_id (by rw [Measure.map_id,sourceGaussianBase_eq_gaussianReal]) c
  have he (i : Slot) := measurePreserving_eval_infinitePi
    («μ»:=fun _ : Slot => sourceGaussianBase) i
  have hfi (i : Slot) : Integrable (f i) μ :=
    ((he i).integrable_comp_of_integrable hf).const_mul _
  let m := ∫ x : ℝ, exp (c*|x|) ∂sourceGaussianBase
  have hm : 0 ≤ m := integral_nonneg fun _ => (exp_pos _).le
  have hh (i : Slot) : (∫⁻ X, ENNReal.ofReal (f i X) ∂μ) = ENNReal.ofReal (slotWeight i*m) := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hfi i) (.of_forall (hn i))]
    dsimp only [f,m]
    rw [integral_const_mul,←(he i).map_eq,integral_map (he i).measurable.aemeasurable
      (by fun_prop : Measurable (fun x : ℝ => exp (c*|x|))).aestronglyMeasurable]
    rfl
  have hfin : (∫⁻ X, 1 + ∑' i, ENNReal.ofReal (f i X) ∂μ) < ⊤ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul,
      lintegral_tsum (fun i => (hfi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    simp_rw [hh]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (slot_nonneg i) hm)
      (slot_summable.mul_right m)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩
  have hm₀ : Measurable (fun X => ∑' i, rawWeight (sample X) i) := by
    simpa only [chordSize,add_sub_cancel_left] using chordSize_meas.sub_const 1
  refine ⟨(hm₀.const_mul r).exp.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)]
  apply lt_of_le_of_lt (lintegral_mono_ae _) hfin
  filter_upwards [regular_ae] with X hX
  apply le_of_tendsto (ENNReal.tendsto_ofReal
    (((sample_summable X).hasSum.const_mul r).rexp))
  filter_upwards with t
  simp only [HeatLinkMaxwell.sample,if_pos hX]
  apply (ENNReal.ofReal_le_ofReal
    (padded_jensen slotWeight (fun i => |X i|) slot_nonneg slot_summable r t)).trans
  rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun i _ => hn i X),ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i X)]
  exact add_le_add le_rfl (ENNReal.sum_le_tsum t)

end UV.CriticalWilson.JointSource
