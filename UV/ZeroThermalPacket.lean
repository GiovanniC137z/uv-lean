import UV.ZeroRayLattice
import UV.ContinueHeatMaxwellQuotient

/-! The massive inverse carries the heat symbol at the very same width as the marked Wilson links. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace ContDiff
namespace UV.ThermalTrace

local instance instZeroThermalPacketMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroThermalPacketBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

local notation "V" => OSFourSpace

set_option maxHeartbeats 1800000

open private transfer_cont from UV.RelativeChordSoftGraph

theorem heat_leg {m : ℝ} (hm : 0 < m) (σ : ℝ) (v : V) :
    propagator m σ v = freeDiracPropagator m (exp (-(σ^2*‖v‖^2)) • v) := by
  let w := exp (-(σ^2*‖v‖^2)) • v
  have he : (m:ℂ) • (1:DiracMatrix) + kinetic σ v = freeDiracSymbol m w := by
    change _ = compressedCliffordVertex w + (m:ℂ) • (1:DiracMatrix)
    rw [add_comm]
    exact congrArg (· + (m:ℂ) • (1:DiracMatrix)) (map_smul compressedCliffordVertex _ _).symm
  rw [propagator,he,Matrix.inv_eq_right_inv (freeDiracSymbol_mul_propagator hm w)]

theorem thermal_cont {m σ : ℝ} (hm : 0<m) (hs : 0<σ) {n : ℕ} (u : ConeUnitDirection)
    (c : ℝ) (a : Fin (n+1) → ℝ) :
    Continuous (fun z : OSFourSpace×OSFourSpace => (transferVertex u c a z.1).block m σ z.2) := by
  simp only [Vertex.block,heat_leg hm]
  apply Continuous.mul _ (transfer_cont hs u c a)
  have hc : Continuous (freeDiracPropagator m) := by
    have hn (k : OSFourSpace) : freeDiracNumerator m k= -compressedCliffordVertex k+(m:ℂ) • 1 := by
      simp [freeDiracNumerator,compressedCliffordVertex,neg_smul]
    unfold freeDiracPropagator
    simp_rw [hn]
    apply Continuous.smul
    · apply Continuous.inv₀ (by fun_prop)
      intro x; exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact compressedCliffordVertex.continuous.neg.add continuous_const
  exact hc.comp (by unfold transferVertex; dsimp; fun_prop)

theorem thermal_budget {m σ : ℝ} (hm : 0<m) (hs : 0<σ) {n : ℕ} (u : ConeUnitDirection)
    (c : ℝ) (a : Fin (n+1) → ℝ) {R : ℝ} (hR : 0≤R) :
    ∃ B : ℝ, 0≤B ∧ ∀ p k : OSFourSpace, ‖p‖≤R →
      ‖(transferVertex u c a p).block m σ k‖≤B*normalPacketWeight k := by
  obtain ⟨K,hK,H⟩ := charged_contact_moment_all_widths n 6
  let L := 1+‖c‖*R+∑ i,‖a i‖*R
  have hwidth : 0<min σ 1 := lt_min hs zero_lt_one
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨m⁻¹*(K*σ^n*((min σ 1)^6)⁻¹*L^6),by positivity,?_⟩
  intro p k hp
  let v := transferVertex u c a p
  have size : v.transferSize≤L := by
    simp only [v,transferVertex,Vertex.transferSize,norm_smul,L]
    gcongr
  have size0 : 0≤v.transferSize := by unfold Vertex.transferSize; positivity
  have cost := (H v σ hs k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ size0 size 6) (by positivity))
  have loc : ‖v.contact σ k‖≤(K*σ^n*((min σ 1)^6)⁻¹*L^6)*normalPacketWeight k := by
    rw [normalPacketWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]; exact cost
  exact (norm_mul_le ..).trans ((mul_le_mul (propagator_norm hm σ _) loc (norm_nonneg _) (inv_pos.mpr hm).le).trans_eq (by ring))


def contactTerm (m σ : ℝ) (u : ConeUnitDirection) (p k : V) : ℂ :=
  ((transferVertex u 0 ![1,-1] p).block m σ k).trace

def bubbleTerm (m σ : ℝ) (u : ConeUnitDirection) (p k : V) : ℂ :=
  ((transferVertex u 0 (fun _ : Fin 1 => 1) p).block m σ k *
    (transferVertex u 1 (fun _ : Fin 1 => -1) p).block m σ k).trace

def thermalResponse (m σ : ℝ) (u : ConeUnitDirection) (p k : V) : ℝ :=
  (contactTerm m σ u p k - bubbleTerm m σ u p k).re

variable {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (u : ConeUnitDirection)
include hm hs

theorem response_continuous :
    Continuous (Function.uncurry (thermalResponse m σ u)) := by
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.comp ((tr.continuous.comp (thermal_cont hm hs u 0 ![1,-1])).sub
    (tr.continuous.comp ((thermal_cont hm hs u 0 (fun _ : Fin 1 => 1)).mul
      (thermal_cont hm hs u 1 (fun _ : Fin 1 => -1)))))

theorem response_pair_bound {R : ℝ} (hR : 0≤R) :
    ∃ C : ℝ, 0≤C ∧ ∀ p k, ‖p‖≤R →
      ‖contactTerm m σ u p k‖ + ‖bubbleTerm m σ u p k‖ ≤ C*normalPacketWeight k := by
  obtain ⟨A,hA,f⟩ := thermal_budget hm hs u 0 (fun _ : Fin 1 => 1) hR
  obtain ⟨B,hB,g⟩ := thermal_budget hm hs u 1 (fun _ : Fin 1 => -1) hR
  obtain ⟨D,hD,h⟩ := thermal_budget hm hs u 0 ![1,-1] hR
  refine ⟨4*(D+B*A),by positivity,?_⟩
  intro p k hp
  have w : normalPacketWeight k≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg k]))
  have g0 := (g p k hp).trans (mul_le_of_le_one_right hB w)
  have product := (norm_mul_le ..).trans (mul_le_mul (f p k hp) g0 (norm_nonneg _) (by unfold normalPacketWeight; positivity))
  have tr (M : DiracMatrix) {z : ℝ} (hh : ‖M‖≤z) := (wilson_trace_le_opnorm M).trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4))
  exact (add_le_add (tr _ (h p k hp)) (tr _ product)).trans_eq (by ring)

end UV.ThermalTrace