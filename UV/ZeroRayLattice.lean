import UV.RelativeChordSoftLimit
import UV.ContinueRelativeVarianceShape
import UV.HeatLinkGraphDepth
import Mathlib.Tactic

/-! The actual growing-box two-mark trace on the transverse soft ray.
The volume normalization and the optional squared phase charge are kept
outside the spin trace. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology
namespace UV.RelativeSoft

open private reciprocalBasis physicalMode physicalMode_injective physicalMode_coe from UV.RelativeChordConstantDeterminant
open private block_widths_param from UV.HeatLinkGraphDepth

local instance rayDiracMeasurable : MeasurableSpace DiracMatrix := borel _
local instance rayDiracBorel : BorelSpace DiracMatrix := ⟨rfl⟩

/-- Pull the scaled packet estimate back to the integer momentum labels
using the unit mesh, then divide by the physical volume. -/
theorem packet_per_volume :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      Summable (fun k : TorusMode => normalPacketWeight (boxMomentum d k)) ∧
      (∑' k, normalPacketWeight (boxMomentum d k)) / (2 * π / d) ^ 4 ≤ B := by
  let b := reciprocalBasis (show (0 : ℝ) < 1 from zero_lt_one)
  haveI : Countable (NormalReciprocalLattice b) :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (fun i : Fin 4 => b i))))
  obtain ⟨B, hB, H⟩ := normal_lattice_scaled_packet_shifts b
  refine ⟨B / (2 * π) ^ 4, by positivity, ?_⟩
  intro d hd h1
  let f := fun x : OSFourSpace => normalPacketWeight (d • x)
  let g := fun x : NormalReciprocalLattice b => f x
  have hf : Measurable f := by unfold f normalPacketWeight; fun_prop
  have hi : Integrable f (normalLatticeMeasure b) := by
    simpa only [add_zero] using (H d hd h1 0).1
  have hg : Integrable g Measure.count :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hi
  have hg' : Summable g := (integrable_count_iff.mp hg).of_norm
  let e : TorusMode → NormalReciprocalLattice b := physicalMode zero_lt_one
  have he : Function.Injective e := physicalMode_injective zero_lt_one
  have eq (k : TorusMode) : g (e k) = normalPacketWeight (boxMomentum d k) := by
    simp only [g, e, f, physicalMode_coe, boxMomentum, one_smul]
  have hj : Summable (fun k => normalPacketWeight (boxMomentum d k)) :=
    (hg'.comp_injective he).congr eq
  refine ⟨hj, ?_⟩
  have hc : (∑' k, normalPacketWeight (boxMomentum d k)) ≤ ∑' x, g x :=
    Summable.tsum_le_tsum_of_inj e he
      (fun x _ => by unfold g f normalPacketWeight; positivity)
      (fun k => (eq k).ge) hj hg'
  have hsum : (∫ x, f x ∂normalLatticeMeasure b) = ∑' x, g x := by
    rw [normalLatticeMeasure, integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
    simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      using integral_countable' hg
  have hbound : (∫ x, f x ∂normalLatticeMeasure b) ≤ B * (d ^ 4)⁻¹ := by
    simpa only [add_zero] using (H d hd h1 0).2
  rw [hsum] at hbound
  refine (div_le_div_of_nonneg_right (hc.trans hbound) (by positivity : 0 ≤ (2 * π / d) ^ 4)).trans_eq ?_
  field_simp

def rayBox (κ α m z R : ℝ) (r : Depth) (t : ℝ) : ℝ :=
  z ^ 2 * boxPolarization R⁻¹ r m (softDepthWidth κ α r) 1 softTransverse
    (heatSectorCoordinates (softRayMomentum t))

theorem rayBox_limit {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (α z : ℝ) (r : Depth) (j : Fin 4) :
    Tendsto (fun R => rayBox κ α m z R r (softRayIndex j / R)) atTop
      (𝓝 (commonDepthContinuumCoeff κ α m z r)) := by
  have hσ : 0 < softDepthWidth κ α r := Real.sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have ht : Tendsto (fun R : ℝ => softRayIndex j / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hp : Tendsto (fun R : ℝ => heatSectorCoordinates (softRayMomentum (softRayIndex j / R)))
      atTop (𝓝 0) := by
    simpa only [softRayMomentum, zero_smul, map_zero, Function.comp_def] using
      (heatSectorCoordinates.continuous.continuousAt.tendsto.comp
        (ht.smul_const softLongitudinal.val))
  have h := relative_chord_box_soft_limit (d := fun R : ℝ => R⁻¹)
    tendsto_inv_atTop_zero ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr => inv_pos.mpr hr)
    hp hm hσ r 1 softTransverse
  rw [relative_chord_unit_hessian hm hσ] at h
  exact tendsto_const_nhds.mul h

theorem measurable_sum_depth {ι : Type*} [Countable ι] {f : Depth → ι → ℝ}
    (hf : ∀ i, Measurable (fun r => f r i)) (hi : ∀ r, Summable (f r)) :
    Measurable (fun r => ∑' i, f r i) := by
  classical
  refine measurable_of_tendsto_metrizable'
    (f := fun s : Finset ι => fun r => ∑ i ∈ s, f r i) atTop ?_ ?_
  · exact fun s => Finset.measurable_sum s fun i _ => hf i
  · exact tendsto_pi_nhds.mpr fun r => (hi r).hasSum

theorem relative_polarization_measurable {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (α : ℝ) (u : ConeUnitDirection) (p k : OSFourSpace) :
    Measurable (fun r => relativePolarization m (softDepthWidth κ α r) 1 u p k) := by
  have hs : Measurable (softDepthWidth κ α) := by
    unfold softDepthWidth softDepthWidthSq
    fun_prop
  have hp (r : Depth) : 0 < softDepthWidth κ α r :=
    Real.sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have hb {n : ℕ} (v : Vertex n) (k : OSFourSpace) :
      Measurable (fun r => v.blockAtWidths m 0 (softDepthWidth κ α r) k) :=
    block_widths_param v hm measurable_const hs hp k
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  exact measurable_const.mul (Complex.continuous_re.measurable.comp
    ((tr.continuous.measurable.comp (hb (transferVertex u 0 ![1,-1] p) k)).sub
      (tr.continuous.measurable.comp
        ((hb (transferVertex u 0 (fun _ : Fin 1 => 1) p) k).mul
          (hb (transferVertex u 1 (fun _ : Fin 1 => -1) p) k)))))

theorem rayBox_measurable {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (α z R t : ℝ) (hR : 0 < R) : Measurable (fun r => rayBox κ α m z R r t) := by
  let p := heatSectorCoordinates (softRayMomentum t)
  have hp (r : Depth) : 0 < softDepthWidth κ α r :=
    Real.sqrt_pos.mpr (softDepthWidthSq_pos hκ r)
  have htrace := relative_polarization_measurable hκ hm α softTransverse p
  have hsum := measurable_sum_depth
    (f := fun r k => relativePolarization m (softDepthWidth κ α r) 1 softTransverse p (boxMomentum R⁻¹ k))
    (fun k => htrace (boxMomentum R⁻¹ k))
    (fun r => (relative_chord_polarization_integrable (inv_pos.mpr hR) hm (hp r) 1 softTransverse p).2.of_norm)
  unfold rayBox boxPolarization
  exact measurable_const.mul ((by fun_prop : Measurable (fun r : Depth => exp (-(2 * (r : ℝ) * ‖p‖)))).mul
    (hsum.div_const _))

end UV.RelativeSoft
