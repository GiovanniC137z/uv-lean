import UV.RelativeChordConstantDeterminant
import UV.HeatLinkPhotonTimes
import Mathlib.Tactic

/-! Normalized marked Maxwell sums on the growing four-torus.
The width in the unit lattice is r*d, where d is the mesh in physical
momentum. This pays for both powers of the massless covariance.
As in the source, the harmonic mode contributes zero. -/

noncomputable section
open MeasureTheory Real UV.SectorPlane UV.HeatLinkMarks UV.FurtherCurvatureShell
namespace UV.RelativeSoft

open private reciprocalBasis physicalMode physicalMode_injective physicalMode_coe from UV.RelativeChordConstantDeterminant
open private absorb_polynomial from UV.HeatLinkPhotonTimes

theorem photon_mesh_identity {d : ℝ} (hd : 0 < d) (r : ℝ) (k : TorusMode) :
    photon r (boxMomentum d k) = (d ^ 2)⁻¹ * photon (r * d) (boxMomentum 1 k) := by
  simp only [photon, boxMomentum, one_smul, norm_smul, Real.norm_of_nonneg hd.le, mul_pow]
  rw [show 2 * r * (d * ‖ChargedDirichlet.modeVector k‖) =
    2 * (r * d) * ‖ChargedDirichlet.modeVector k‖ by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem photon_per_volume :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      Summable (fun k : TorusMode => photon r (boxMomentum d k)) ∧
      (∑' k, photon r (boxMomentum d k)) / (2 * π / d) ^ 4 ≤ B * (r ^ 2)⁻¹ := by
  let b := reciprocalBasis (show (0 : ℝ) < 1 from zero_lt_one)
  haveI : Countable (NormalReciprocalLattice b) :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (fun i : Fin 4 => b i))))
  obtain ⟨B,hB,H⟩ := photon_sampling b
  refine ⟨B / (2 * π) ^ 4, by positivity, ?_⟩
  intro d hd h1 r hr hr1
  let g := fun x : NormalReciprocalLattice b => photon (r * d) x
  have hf : Measurable (photon (r * d)) := by unfold photon; fun_prop
  obtain ⟨hi,hbound⟩ := H (r * d) (mul_pos hr hd) (mul_le_one₀ hr1 hd.le h1)
  have hg : Integrable g Measure.count :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hi
  have hg' : Summable g := (integrable_count_iff.mp hg).of_norm
  let e : TorusMode → NormalReciprocalLattice b := physicalMode zero_lt_one
  have he : Function.Injective e := physicalMode_injective zero_lt_one
  have eq (k : TorusMode) : g (e k) = photon (r * d) (boxMomentum 1 k) := by
    simp only [g, e, physicalMode_coe]
  have hj : Summable (fun k => photon (r * d) (boxMomentum 1 k)) :=
    (hg'.comp_injective he).congr eq
  have hc : (∑' k, photon (r * d) (boxMomentum 1 k)) ≤ ∑' x, g x :=
    Summable.tsum_le_tsum_of_inj e he (fun x _ => by unfold g photon; positivity)
      (fun k => (eq k).ge) hj hg'
  have hsum : (∫ x, photon (r * d) x ∂normalLatticeMeasure b) = ∑' x, g x := by
    rw [normalLatticeMeasure, integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
    simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      using integral_countable' hg
  rw [hsum] at hbound
  simp_rw [photon_mesh_identity hd]
  refine ⟨hj.mul_left _, ?_⟩
  rw [tsum_mul_left]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc.trans hbound) (by positivity : 0 ≤ (d ^ 2)⁻¹))
    (by positivity : 0 ≤ (2 * π / d) ^ 4)).trans_eq ?_
  field_simp

theorem photon_polynomial (n : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1)
    (p : OSFourSpace) :
    (1 + ‖p‖) ^ n * photon r p ≤
      (exp 1 * n.factorial / r ^ n) * photon (r / 2) p := by
  have h := absorb_polynomial hr h1 (norm_nonneg p) n
  unfold photon
  rw [show -(2 * r * ‖p‖) = -(r * ‖p‖) + -(2 * (r / 2) * ‖p‖) by ring,
    exp_add, mul_div_assoc]
  exact (mul_assoc _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right h (by positivity))

theorem photon_moment_per_volume (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      let F := fun k => (1 + ‖boxMomentum d k‖) ^ n * photon r (boxMomentum d k)
      Summable F ∧ (∑' k, F k) / (2 * π / d) ^ 4 ≤ B * (r⁻¹) ^ (n + 2) := by
  obtain ⟨B,hB,H⟩ := photon_per_volume
  refine ⟨4 * exp 1 * n.factorial * B, by positivity, ?_⟩
  intro d hd hd1 r hr hr1 F
  obtain ⟨hi,hq⟩ := H d hd hd1 (r / 2) (by positivity) (by linarith)
  have h := hi.mul_left (exp 1 * (n.factorial : ℝ) / r ^ n)
  have hb (k : TorusMode) := photon_polynomial n hr hr1 (boxMomentum d k)
  have hf : Summable F := Summable.of_nonneg_of_le
    (fun k => by unfold F photon; positivity) hb h
  refine ⟨hf, ?_⟩
  have ht := hf.tsum_le_tsum hb h
  rw [tsum_mul_left] at ht
  apply (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (2 * π / d) ^ 4)).trans
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ exp 1 * n.factorial / r ^ n)).trans_eq ?_
  rw [pow_add,inv_pow r n,inv_pow r 2]
  field_simp <;> ring

end UV.RelativeSoft
