import UV.ZeroThermalPacket

/-! Change the loop routing only after absolute integrability of the two original traces has been proved. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace ContDiff
namespace UV.ThermalTrace

local instance instZeroThermalCenterMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroThermalCenterBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

local notation "V" => OSFourSpace

set_option maxHeartbeats 3800000

def direct (m σ : ℝ) (u : ConeUnitDirection) (p k : V) :=
  (contactTerm m σ u p k).re

def twoStep (m σ : ℝ) (u : ConeUnitDirection) (p k : V) :=
  (bubbleTerm m σ u p k).re

variable {m σ : ℝ} (hm : 0<m) (hs : 0<σ)
include hm hs

theorem thermal_integrable (u : ConeUnitDirection) (p : V) :
    Integrable (direct m σ u p) ∧ Integrable (twoStep m σ u p) := by
  obtain ⟨A,_,h⟩ := response_pair_bound hm hs u (norm_nonneg p)
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  have hc : Continuous (fun k : V => (p,k)) := by fun_prop
  have hl : Continuous (direct m σ u p) :=
    by
      have a := Complex.continuous_re.comp (tr.continuous.comp ((thermal_cont hm hs u 0 ![1,-1]).comp hc))
      simp only [Function.comp_def] at a
      exact a
  have hr : Continuous (twoStep m σ u p) :=
    by
      have a := Complex.continuous_re.comp (tr.continuous.comp (((thermal_cont hm hs u 0
        (fun _ : Fin 1 => 1)).mul (thermal_cont hm hs u 1 (fun _ : Fin 1 => -1))).comp hc))
      simp only [Function.comp_def] at a
      exact a
  have hi := normal_packet_weight_integrable.const_mul A
  exact ⟨hi.mono' hl.aestronglyMeasurable (ae_of_all _ fun k =>
    (Complex.abs_re_le_norm _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (h p k le_rfl))),
    hi.mono' hr.aestronglyMeasurable (ae_of_all _ fun k =>
    (Complex.abs_re_le_norm _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (h p k le_rfl)))⟩

theorem recenter (u : ConeUnitDirection) (p z : V) :
    (∫ k, thermalResponse m σ u p k) =
    ∫ k, direct m σ u p k - twoStep m σ u p (k+z) := by
  obtain ⟨h₁,h₂⟩ := thermal_integrable hm hs u p
  have ht : Integrable (fun k => twoStep m σ u p (k+z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable h₂
  change (∫ k, direct m σ u p k - twoStep m σ u p k) = _
  rw [integral_sub h₁ h₂,integral_sub h₁ ht,integral_add_right_eq_self]

end UV.ThermalTrace