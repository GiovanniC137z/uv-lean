import UV.OpticalEndpointOrderedModes

/-! Removal of a tip stop for an integrable observable on the joint law. The indicator uses the minimum of the entire continuous path, including both boundaries of the time slab. -/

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


open Gap
def survive (N:ℕ) := {p:M.Path | peak p≤(N:ℝ)}
theorem survive_m (N:ℕ) : MeasurableSet (M.survive N) :=
  measurableSet_le peak_m measurable_const
theorem survival (N:ℕ) {p:M.Path} (h:p∈M.survive N) {t:ℝ} (ht:t∈Icc (0:ℝ) M.T) :
    (p.val t)⁻¹≤(N:ℝ) := (peak_controls M.ht p ht).trans h

variable {X:Type} [MeasurableSpace X] {μ:Measure X} {π₁:X→M.Path} {E:Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem survival_limit (m:Measurable π₁) {f:X→E} (i:Integrable f μ) :
    Tendsto (fun N=>∫ x,(π₁ ⁻¹' M.survive N).indicator f x ∂μ) atTop (𝓝 (∫ x,f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x=>‖f x‖)
  · exact fun N=>(i.indicator ((M.survive_m N).preimage m)).aestronglyMeasurable
  · exact i.norm
  · exact fun N=>ae_of_all _ fun x=>norm_indicator_le_norm_self _ _
  · refine ae_of_all _ fun x=>tendsto_const_nhds.congr' ?_
    obtain ⟨N,h⟩:=exists_nat_ge (peak (π₁ x))
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (indicator_of_mem (show x∈π₁ ⁻¹' M.survive k from
      h.trans (Nat.cast_le.mpr hk)) f).symm

open UV.SlabPhoton
theorem vacuum_stop (R:M.SlabState) (small:2*|M.g|<M.m) {I:Type} [Countable I]
    (b:HilbertBasis I ℝ NoiseSpace) (e:ℝ) :
    let Z:=fun x:M.Path × (I→ℝ)=>M.realPartition x.1 (M.gauge b x) e
    let ρ:=R.ρ.prod (white I)
    Tendsto (fun N=>∫ x,(Prod.fst ⁻¹' M.survive N).indicator Z x ∂ρ) atTop
      (𝓝 (∫ x,Z x ∂ρ)) := M.survival_limit measurable_fst (M.maxwell_average R small b e).1

theorem graph_stop (R:M.SlabState) (small:2*|M.g|<M.m) (q:M.TimeSample) :
    let ρ:=R.ρ.prod (((tuples M.timeSlots.strings q.d).prod q.μ).prod (carriers q.n q.ν))
    Tendsto (fun N=>∫ x,(Prod.fst ⁻¹' M.survive N).indicator (M.timeReading q) x ∂ρ)
      atTop (𝓝 (M.timeTerm R small q).value) :=
  M.survival_limit measurable_fst (M.time_finite R small q)

end Model

end UV.OpticalMoment
