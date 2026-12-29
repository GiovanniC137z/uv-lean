import UV.OpticalEndpointLightPositiveHeat
import UV.OpticalEndpointLightFreeGraph

/-! Only free transfer data enter here. V is the Hilbert domain of 1 + the vacuum-referenced free generator on the unselected coordinates. The free joint ground probability turns the free ground into the constant one. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}

structure Heat (V:Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (P:Measure Ω)
    [IsProbabilityMeasure P] where
  J:V→L[ℂ]State P
  bounded:∀ x,‖J x‖≤‖x‖
  inj:Function.Injective J
  total:DenseRange J
  comp:IsCompactOperator J
  unit:V
  ground:J unit=vacuum P
  at_floor:‖unit‖=1
  spectrum:Resolution.Frame J

namespace Heat
variable [IsProbabilityMeasure P] [CompleteSpace V] (H:Heat V P)
open Resolution

theorem contract (p:Preserves H.spectrum) (x:V):∃ y:V,H.J y=positive (H.J x) ∧ ‖y‖≤‖x‖:=by
  apply H.spectrum.attain _ (norm_nonneg _)
  intro t m
  apply le_trans _ (H.spectrum.deficit_le x m)
  unfold Frame.deficit
  rw [positive_norm]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (modulus_comparison p _ m) _) m.le

def domain (p:Preserves H.spectrum):Free V P where
  J:=H.J
  contract:=H.bounded
  inj:=H.inj
  total:=H.total
  comp:=H.comp
  unit:=H.unit
  ground:=H.ground
  A x:=(H.contract p x).choose
  abs x:=(H.contract p x).choose_spec.1
  price x:=(H.contract p x).choose_spec.2
end Heat


end UV.RadialLight
