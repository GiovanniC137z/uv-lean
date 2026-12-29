import UV.RelativisticFlightTowerDifference

/-! Continuity of the full relative determinant under pointwise variations dominated by a bounded kernel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
open UV.ExpandedFredholm UV.WilsonCharge
open scoped Matrix.Norms.Frobenius
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  {I:Type} [Countable I] [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 μ))
  (V U A B:Bounded X)

variable {Y:Type} [TopologicalSpace Y] [FirstCountableTopology Y]
  {P Q:Y→Bounded X}

structure Regular (P:Y→Bounded X):Prop where
  c:∀ x y,Continuous (fun p=>(P p).val x y)
  u:∃ A:ℝ,∀ p x y,‖(P p).val x y‖≤A

theorem square_limit (h:Regular P) (p:Y):
    Tendsto (fun q=>squareCost μ (delta (P q) (P p))) (𝓝 p) (𝓝 0):=by
  obtain ⟨C,bnd⟩:=h.u
  let F:=fun q (z:X × X)=>‖(delta (P q) (P p)).val z.1 z.2‖^2
  have a (z:X × X):Tendsto (fun q=>F q z) (𝓝 p) (𝓝 0):=by
    simpa [F,delta] using (((h.c z.1 z.2).tendsto p).sub_const ((P p).val z.1 z.2)).norm.pow 2
  have l:Tendsto (fun q=>∫ z,F q z ∂μ.prod μ) (𝓝 p) (𝓝 (∫ _:X × X,(0:ℝ) ∂μ.prod μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>(C+C)^2)
      (.of_forall fun q=>((delta (P q) (P p)).measurable.norm.pow_const 2).aestronglyMeasurable)
      _ (integrable_const _) (ae_of_all _ a)
    exact .of_forall fun q=>ae_of_all _ fun z=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (bnd q _ _) (bnd p _ _))) 2
  rwa [integral_zero] at l

theorem relative_continuous (a:Regular P) (c:Regular Q):
    Continuous (fun p=>relative μ b (P p) (Q p)):=by
  apply continuous_iff_continuousAt.mpr
  intro p
  let d:=fun q=>size μ (delta (P q) (P p)) (delta (Q q) (Q p))
  have l:Tendsto d (𝓝 p) (𝓝 0):=by
    simpa only [add_zero,Real.sqrt_zero] using ((square_limit μ c p).add (square_limit μ a p)).sqrt
  have e:=(((l.const_add (size μ (P p) (Q p))).add_const 1).pow 2).div_const 2
  have j:=e.rexp.mul l
  rw [mul_zero] at j
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j
      (.of_forall fun _=>norm_nonneg _) (.of_forall fun _=>difference μ b ..))

end Tower

end Model

end UV.OpticalMoment
