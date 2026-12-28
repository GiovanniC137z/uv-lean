import UV.OpticalEndpointOrderedRows

/-! A trace estimate with an integrable anchor instead of a uniform bound. All remaining links use only the row integrals, even at arbitrary lengths. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace SlabOrder

open SlabKernel
variable {X:Type} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
    {P N:Bounded X} {r:ℝ}

theorem anchor_sew (P N:Bounded X) {A:ℝ} (ha:0≤A)
    (h:∀ x,(∫ y,‖P.val x y‖ ∂μ)≤r) (y:X) (b:∀ x,‖N.val x y‖≤A) (x:X) :
    ‖(sew μ P N).val x y‖≤r*A := by
  have i:Integrable (fun z=>P.val x z) μ:=Integrable.of_bound
    (P.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable P.bound
    (ae_of_all _ (P.bounded x))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ (fun _=>norm_nonneg _)) (i.norm.mul_const A)
    (ae_of_all _ fun z=>(norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (b z) (norm_nonneg _)))).trans ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h x) ha

theorem odd_row (hr:0≤r) (a:∀ x,(∫ y,‖P.val x y‖ ∂μ)≤r)
    (b:∀ x,(∫ y,‖N.val x y‖ ∂μ)≤r) (n:ℕ) (x:X) :
    (∫ y,‖(oddChain μ P N n).val x y‖ ∂μ)≤(r^2)^n*r := by
  have step (F G:Bounded X) {C:ℝ} (hc:0≤C) (f:∀ x,(∫ z,‖F.val x z‖ ∂μ)≤r)
      (g:∀ z,(∫ y,‖G.val z y‖ ∂μ)≤C) (x:X) :
      (∫ y,‖(sew μ F G).val x y‖ ∂μ)≤r*C := by
    have i:Integrable (fun z=>F.val x z) μ:=Integrable.of_bound
      (F.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable F.bound
      (ae_of_all _ (F.bounded x))
    have d:Integrable (fun p:X × X=>‖F.val x p.1‖*‖G.val p.1 p.2‖) (μ.prod μ) := by
      refine Integrable.of_bound ((F.measurable.comp (measurable_const.prodMk measurable_fst)).norm.mul
        G.measurable.norm).aestronglyMeasurable (F.bound*G.bound) (ae_of_all _ fun z=>?_ )
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (F.bounded ..) (G.bounded ..) (norm_nonneg _) F.nonneg
    refine (integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
      d.integral_prod_right (ae_of_all _ fun y=>?_)).trans ?_
    · simpa only [norm_mul] using norm_integral_le_integral_norm
        (μ:=μ) (fun z=>F.val x z*G.val z y)
    rw [←integral_prod_symm _ d,integral_prod _ d]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _=>integral_nonneg (fun _=>by positivity))
      (i.norm.mul_const C) (ae_of_all _ fun z=>?_)).trans ?_
    · dsimp only
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (g _) (norm_nonneg _)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (f _) hc
  induction n generalizing x with
  | zero=>simpa only [oddChain,pow_zero,one_mul] using a x
  | succ n ih=>
    exact (step P _ (by positivity) a (step N _ (by positivity) b ih) x).trans_eq (by rw [pow_succ];ring)

end SlabOrder

end UV.OpticalMoment
