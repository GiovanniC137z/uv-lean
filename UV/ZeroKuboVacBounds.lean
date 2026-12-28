import UV.ZeroKuboVacMultiplied

/-! The absolute trace bound pays the full slab volume. The bound with two insertions pays only their Cameron–Martin norm. No photon momentum cutoff enters the constants. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {m σ g R U : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L : ℝ)

theorem from_positive {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hp : ∀ x,0≤f x) {C : ℝ} (hC : 0≤C)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x,f x ∂μ) ≤ C := by
  have hn : 0 ≤ᵐ[μ] f := ae_of_all μ hp
  have hi : Integrable f μ :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp h⟩

def capacity (L R : ℝ) := (slab L R).real univ

theorem capacity_nn (L R : ℝ) : 0 ≤ capacity L R := measureReal_nonneg

include hs hg hR
theorem absolute (n : ℕ) :
    Integrable (fun P => |signed m σ g R P|) (polygons L R (n+1)) ∧
    (∫ P,|signed m σ g R P| ∂polygons L R (n+1)) ≤ capacity L R * bill m σ g R n := by
  have h := (signed_meas m σ g R (n+1)).abs
  apply from_positive h (fun _ => abs_nonneg _)
    (mul_nonneg (capacity_nn ..) (bill_nn hs ..))
  rw [over_sum h.ennreal_ofReal]
  exact exchange hs hg hR L (F:=fun _ d => ENNReal.ofReal |sign m σ g d|)
    (((sign_meas m σ g _).abs.comp measurable_snd).ennreal_ofReal)
    (capacity_nn ..) (fun w d => mass_payment hs L m g w d R)

theorem marked {B : Background R} (hB : Control B U) (n : ℕ) :
    Integrable (fun P => |signed m σ g R P| * charge B P ^2) (polygons L R (n+1)) ∧
    (∫ P,|signed m σ g R P| * charge B P ^2 ∂polygons L R (n+1)) ≤
      52192 * U * bill m σ g R n := by
  have h := (signed_meas m σ g R (n+1)).abs.mul ((charge_meas B _).pow_const 2)
  have hu : 0≤52192*U := mul_nonneg (by norm_num) hB.nn
  apply from_positive h (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (mul_nonneg hu (bill_nn hs ..))
  rw [over_sum h.ennreal_ofReal]
  simp only [charge,←actual_current]
  exact exchange hs hg hR L
    (F:=fun z d => ENNReal.ofReal (|sign m σ g d| * current B d z ^2))
    ((((sign_meas m σ g _).abs.comp measurable_snd).mul
      ((current_cont B _).measurable.pow_const 2)).ennreal_ofReal)
    hu (fun w d => mark_payment (zero_lt_one.trans_le hR) hs hB L m g w d)

end UV.SlabPhoton.Vacuum
