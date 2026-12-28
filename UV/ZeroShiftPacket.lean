import UV.ZeroRayLattice

/-! Uniform normalized summability with arbitrary real translations of the charged momentum, including translations outside the box. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open private reciprocalBasis physicalMode physicalMode_injective physicalMode_coe from UV.RelativeChordConstantDeterminant

theorem shifted_sum :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ x : V,
      Summable (fun k : TorusMode => normalPacketWeight (boxMomentum d k + x)) ∧
      (∑' k, normalPacketWeight (boxMomentum d k + x)) ≤ B * (d^4)⁻¹ := by
  let b := reciprocalBasis (show (0 : ℝ) < 1 from zero_lt_one)
  haveI : Countable (NormalReciprocalLattice b) :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (fun i : Fin 4 => b i))))
  obtain ⟨B, hB, H⟩ := normal_lattice_scaled_packet_shifts b
  refine ⟨B, hB, ?_⟩
  intro d hd h1 x
  let f := fun y : V => normalPacketWeight (d • (y+d⁻¹ • x))
  let g := fun x : NormalReciprocalLattice b => f x
  have hf : Measurable f := by unfold f normalPacketWeight; fun_prop
  have hi : Integrable f (normalLatticeMeasure b) := by
    exact (H d hd h1 (d⁻¹ • x)).1
  have hg : Integrable g Measure.count :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hi
  have hg' : Summable g := (integrable_count_iff.mp hg).of_norm
  let e : TorusMode → NormalReciprocalLattice b := physicalMode zero_lt_one
  have he : Function.Injective e := physicalMode_injective zero_lt_one
  have eq (k : TorusMode) : g (e k) = normalPacketWeight (boxMomentum d k + x) := by
    simp only [g, e, f, physicalMode_coe, boxMomentum, one_smul,smul_add,smul_inv_smul₀ hd.ne']
  have hj : Summable (fun k => normalPacketWeight (boxMomentum d k + x)) :=
    (hg'.comp_injective he).congr eq
  refine ⟨hj, ?_⟩
  have hc : (∑' k, normalPacketWeight (boxMomentum d k + x)) ≤ ∑' x, g x :=
    Summable.tsum_le_tsum_of_inj e he
      (fun x _ => by unfold g f normalPacketWeight; positivity)
      (fun k => (eq k).ge) hj hg'
  have hsum : (∫ x, f x ∂normalLatticeMeasure b) = ∑' x, g x := by
    rw [normalLatticeMeasure, integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
    simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      using integral_countable' hg
  have hbound : (∫ x, f x ∂normalLatticeMeasure b) ≤ B * (d ^ 4)⁻¹ := by
    exact (H d hd h1 (d⁻¹ • x)).2
  rw [hsum] at hbound
  exact hc.trans hbound

theorem near_envelope {x y : V} (h : ‖x-y‖ ≤ 1) :
    normalPacketWeight x ≤ 2^6 * normalPacketWeight y := by
  have h' : 1+‖y‖ ≤ 2*(1+‖x‖) := by
    linarith [norm_sub_norm_le y x,norm_sub_rev x y,norm_nonneg x]
  rw [normalPacketWeight,normalPacketWeight,←one_div,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) h' 6

end UV.ChargedGrid