import UV.OpticalEndpointArbitraryAnalytic

/-! Measurability of the ordinary nuclear determinant for a jointly measurable kernel. No common pointwise bound across the external parameters is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength


open SlabKernel
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y] (μ:Measure X) [IsFiniteMeasure μ]
  (V U:Y→Bounded X)
  (hv:Measurable (fun p:(Y × X) × X=>(V p.1.1).val p.1.2 p.2))
  (hu:Measurable (fun p:(Y × X) × X=>(U p.1.1).val p.1.2 p.2))
include hv hu

theorem gram_measurable (v w:Lp ℂ 2 μ) :
    Measurable (fun y=>⟪(operator μ (V y)).adjoint v,operator μ (U y) w⟫) := by
  let A:=fun p:Y × X=>∫ t,conj ((V p.1).val t p.2)*v t ∂μ
  let B:=fun p:Y × X=>∫ t,(U p.1).val p.2 t*w t ∂μ
  have hA:Measurable A:=((Complex.continuous_conj.measurable.comp
    (hv.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))).mul
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hB:Measurable B:=(hu.mul ((Lp.stronglyMeasurable w).measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have e (y:Y):⟪(operator μ (V y)).adjoint v,operator μ (U y) w⟫=
      ∫ x,B (y,x)*conj (A (y,x)) ∂μ := by
    rw [ContinuousLinearMap.adjoint_inner_left,operator_transpose_pair,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [operator_coe μ (transposeConj (V y)) v,operator_coe μ (U y) w] with x a b
    rw [RCLike.inner_apply,a,b];rfl
  simp_rw [e]
  exact (hB.mul (Complex.continuous_conj.measurable.comp hA)).stronglyMeasurable.integral_prod_right'.measurable

theorem partition_measurable {I:Type} [Countable I] [DecidableEq I]
    (b:HilbertBasis I ℂ (Lp ℂ 2 μ)) :
    Measurable (fun y=>schurNuclearDet (fun i=>(operator μ (V y)).adjoint (b i))
      (fun i=>operator μ (U y) (b i))) := by
  let F:=fun (t:Finset I) (y:Y)=>Matrix.det (fun i j:t=>
    -⟪(operator μ (V y)).adjoint (b i),operator μ (U y) (b j)⟫)
  have hF (t:Finset I) : Measurable (F t) := by
    simp only [F,Matrix.det_apply]
    apply Finset.measurable_sum;intro s _
    simp only [Units.smul_def,zsmul_eq_mul]
    exact measurable_const.mul (Finset.measurable_prod _ fun i _=>
      (gram_measurable μ V U hv hu (b (s i)) (b i)).neg)
  apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset (Finset I)))
    (fun s=>Finset.measurable_sum s (fun t _=>hF t))
  apply tendsto_pi_nhds.mpr;intro y
  have h:=(nuclear_product b (operator μ (V y)) (operator μ (U y))
    (operator_square_columns _ _ b) (operator_square_columns _ _ b)).1
  let W:=fun i=> -operator μ (U y) (b i)
  have h' : Summable (fun i=>‖(operator μ (V y)).adjoint (b i)‖*‖W i‖) := by
    simpa only [W,norm_neg] using h
  have a:=(schur_nuclear_minor_summable _ _ h').of_norm.hasSum
  simp only [W,inner_neg_right] at a
  exact a


end AllStrength

end UV.OpticalMoment
