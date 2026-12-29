import UV.OpticalEndpointLightFreeGraph
import UV.OpticalEndpointLightTrace

/-! The exact positive square root of the full magnetic potential as an L² multiplier on the free vacuum. Includes pointwise equality with the complete, unsubtracted mode sum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Bath
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable {I:Type} {R:Depth P} {L:Torus I}
open ProbabilityTheory
variable (B:Bath R L) (e:ℝ)


def W (w:Ω):ℝ:=√(B.amount e w).toReal
theorem cost (w:Ω):B.W e w^2=(B.amount e w).toReal:=sq_sqrt ENNReal.toReal_nonneg
variable [Countable I]

theorem measured:Measurable (B.W e):=(B.amount_m e).ennreal_toReal.sqrt
theorem vacuum_cost:MemLp (B.W e) 2 P:=by
  apply (memLp_two_iff_integrable_sq (B.measured e).aestronglyMeasurable).2
  simp_rw [B.cost]
  refine ⟨(B.amount_m e).ennreal_toReal.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).2 ?_⟩
  apply lt_of_le_of_lt _ (B.amount_i e)
  apply lintegral_mono
  intro w
  dsimp only
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem all_modes:∀ᵐ w ∂P,HasSum (fun i=>B.item e i w) (B.W e w^2):=by
  filter_upwards [ae_lt_top (B.amount_m e) (B.amount_i e).ne] with w h
  rw [B.cost]
  have m:(∑' i,ENNReal.ofReal (B.item e i w))≠⊤:=h.ne
  have a:= (ENNReal.summable_toReal m).hasSum
  rw [←ENNReal.tsum_toReal_eq (fun _=>ENNReal.ofReal_ne_top)] at a
  exact a.congr_fun fun i=>(ENNReal.toReal_ofReal (B.nn e i w)).symm

def other:Other P:=⟨B.W e,B.measured e,B.vacuum_cost e⟩

end Bath

end UV.RadialLight
