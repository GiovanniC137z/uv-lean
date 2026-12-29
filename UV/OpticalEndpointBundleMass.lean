import UV.OpticalEndpointBundleRows
import UV.OpticalEndpointArbitraryJoint

/-! Integrated squared Hilbert–Schmidt price of the hopping itself. The spatial adjoint has the same price, even if the two blocks are different. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

def blockBill (t:ℝ) := squareCost μ (K.atTime t)
def chargeCost := ∫ t,blockBill K μ t ∂M.slab

omit [IsFiniteMeasure μ] in
theorem blockCost_nn (t:ℝ) : 0≤blockBill K μ t := square_nn _ _

theorem blockBill_m : Measurable (blockBill K μ) :=
  (K.m.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem blockBill_int : Integrable (blockBill K μ) M.slab := by
  apply Integrable.of_bound (blockBill_m K μ).aestronglyMeasurable (K.C^2*(μ.prod μ).real univ)
  refine ae_of_all _ fun t=>?_
  rw [Real.norm_of_nonneg (blockCost_nn K μ t)]
  rw [←Real.norm_of_nonneg (blockCost_nn K μ t)]
  unfold blockBill squareCost
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun p=>by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.b t p.1 p.2) 2

omit [IsFiniteMeasure μ] in
theorem chargeCost_nn : 0≤M.chargeCost K μ:=integral_nonneg (blockCost_nn K μ)

theorem cost_flip : M.chargeCost K.dagger μ=M.chargeCost K μ := by
  apply integral_congr_ae
  refine ae_of_all _ fun t=>?_
  simp only [blockBill,squareCost,Entry.atTime,Entry.dagger,Complex.norm_conj]
  exact integral_prod_swap (μ:=μ) (ν:=μ) (fun p:X × X=>‖K.hop t p.1 p.2‖^2)

theorem integral_slice (x:X) :
    Integrable (fun z:ℝ × X=>‖K.hop z.1 x z.2‖^2) (M.spaceTime μ) := by
  have a:Measurable (fun z:ℝ × X=>K.hop z.1 x z.2):=
    K.m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact Integrable.of_bound (a.norm.pow_const 2).aestronglyMeasurable (K.C^2)
    (ae_of_all _ fun _=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.b _ _ _) 2)

theorem cost_swap :
    (∫ x,∫ z:ℝ × X,‖K.hop z.1 x z.2‖^2 ∂M.spaceTime μ ∂μ)=M.chargeCost K μ := by
  let f:=fun p:X × ℝ × X=>‖K.hop p.2.1 p.1 p.2.2‖^2
  have j:Integrable f (μ.prod (M.spaceTime μ)):=by
    have m:Measurable (fun p:X × ℝ × X=>K.hop p.2.1 p.1 p.2.2):=
      K.m.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
    exact Integrable.of_bound (m.norm.pow_const 2).aestronglyMeasurable (K.C^2)
      (ae_of_all _ fun _=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (K.b _ _ _) 2)
  rw [integral_integral_swap j,spaceTime,integral_prod _ j.integral_prod_right]
  unfold chargeCost
  apply integral_congr_ae
  refine ae_of_all _ fun t=>?_
  rw [blockBill,squareCost,integral_prod_symm _ (Magnetic.square_int μ (K.atTime t))]
  rfl

end Model

end UV.OpticalMoment
