import UV.RelativisticFlightTowerAverage

/-! Uniform translated spatial sums survive a probability mixture of arbitrary shifts. This includes the whole set of chord fractions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

def capacity:=Grid.ceiling M.δ 4

theorem lattice (x:S):
    Summable (fun k:Site=>Grid.shell 4 (M.momentum k+x)) ∧
    (∑' k:Site,Grid.shell 4 (M.momentum k+x))≤capacity M:=
  Grid.clipped M.spacings x (by norm_num)

theorem capacity_nn:0≤capacity M:=(tsum_nonneg (fun _=>Grid.shell_nn ..)).trans (lattice M 0).2

variable {V:Type} [MeasurableSpace V] {μ:Measure V} [IsProbabilityMeasure μ] {f:V→S}
def shell (μ:Measure V) (f:V→S) (k:Site):=∫ v,Grid.shell 4 (M.momentum k+f v) ∂μ
omit [IsProbabilityMeasure μ] in
theorem shell_nn (k:Site):0≤shell M μ f k:=integral_nonneg fun _=>Grid.shell_nn ..
theorem shell_le (k:Site):shell M μ f k≤1:=by
  unfold shell
  apply le_trans (b:=∫ _ : V,(1:ℝ) ∂μ)
  · exact integral_mono_of_nonneg (ae_of_all _ fun _=>Grid.shell_nn ..) (integrable_const _)
      (.of_forall fun _=>Hop.shell_le _)
  simp

theorem shell_i (m:Measurable f) (k:Site):
    Integrable (fun v=>Grid.shell 4 (M.momentum k+f v)) μ:=by
  have a:Measurable (fun v=>Grid.shell 4 (M.momentum k+f v)):=by unfold Grid.shell;fun_prop
  refine Integrable.of_bound a.aestronglyMeasurable 1 (.of_forall fun v=>?_)
  rw [Real.norm_of_nonneg (Grid.shell_nn ..)]
  exact Hop.shell_le _

theorem partial_sum (m:Measurable f) (s:Finset Site):
    (∑ k∈s,shell M μ f k)≤capacity M:=by
  simp only [shell]
  rw [←integral_finset_sum s (fun k _=>shell_i M m k)]
  have h (v:V):(∑ k∈s,Grid.shell 4 (M.momentum k+f v))≤capacity M:=
    ((lattice M (f v)).1.sum_le_tsum s (fun _ _=>Grid.shell_nn ..)).trans (lattice M _).2
  exact (integral_mono_of_nonneg (ae_of_all _ fun _=>Finset.sum_nonneg fun _ _=>Grid.shell_nn ..)
    (integrable_const _) (ae_of_all _ h)).trans_eq (by simp)

theorem complete (m:Measurable f):
    Summable (shell M μ f) ∧ (∑' k,shell M μ f k)≤capacity M:=by
  have a:=summable_of_sum_le (shell_nn M) (partial_sum M (μ:=μ) m)
  exact ⟨a,hasSum_le_of_sum_le a.hasSum (partial_sum M m)⟩

end Visits
end Tower
end Model
end UV.OpticalMoment
