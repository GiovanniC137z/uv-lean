import UV.ZeroKuboVacData

/-! An integrated estimate for the whole straight segment on the infinite carrier-time line. Tonelli's direction is chosen so that the finite bound precedes the interchange. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


def bar := (volume : Measure ℝ).restrict (Ioc 0 1)
instance : IsProbabilityMeasure bar := by
  constructor
  simp [bar,Real.volume_Ioc]

theorem bar_one : bar.real univ=1 := by simp [measureReal_def]

theorem in_bar : ∀ᵐ t ∂bar,t∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

theorem mean_square {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0:ℝ)..1,f t)^2≤∫ t,f t^2 ∂bar := by
  have hi : Integrable (fun t => f t^2) bar :=
    ((hf.pow 2).intervalIntegrable 0 1).1
  have h := weighted (k:=fun _ => 1) (f:=f) (μ:=bar) (integrable_const _)
    (by simpa only [abs_one,one_mul] using hi)
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [abs_one,one_mul,integral_const,bar_one,one_smul] using h

theorem smooth_average {R B : ℝ} (f : TwoBandPoint → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1,Budget (full R) (fun z => f z t) B) :
    Budget (full R) (fun z => ∫ t in (0:ℝ)..1,f z t) B := by
  have hm : Continuous (fun z => ∫ t in (0:ℝ)..1,f z t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  have hi : Integrable (Function.uncurry fun z t => f z t^2) ((full R).prod bar) := by
    apply (integrable_prod_iff' (hc.pow 2).aestronglyMeasurable).mpr
    refine ⟨(in_bar).mono (fun t ht => (hb t ht).1),?_⟩
    apply (integrable_const B).mono'
      ((hc.pow 2).norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
    filter_upwards [in_bar] with t ht
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (sq_nonneg (_:ℝ))]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hb t ht).2
  have h (z) : (∫ t in (0:ℝ)..1,f z t)^2 ≤ ∫ t,f z t^2 ∂bar :=
    mean_square (hc.comp (continuous_const.prodMk continuous_id))
  have hj := hi.integral_prod_left.mono' (hm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h z))
  refine ⟨hj,(integral_mono hj hi.integral_prod_left h).trans ?_⟩
  change (∫ z,∫ t,f z t^2 ∂bar ∂full R)≤B
  rw [integral_integral_swap hi]
  apply (integral_mono_ae hi.integral_prod_right (integrable_const B)
    ((in_bar).mono (fun t ht => (hb t ht).2))).trans
  rw [integral_const,bar_one,one_smul]

end UV.SlabPhoton.Vacuum
