import UV.AdditionalEndpointMeasure
import UV.ContinueTwoBandProjectors

/-! The lower-tail formula for a joint heat law and the interband weight
in the fixed unit Bloch frame. -/
noncomputable section
open MeasureTheory Set Matrix
open scoped ENNReal Matrix
namespace UV.SectorPlane

def uniformBandCurrent (q t' : ℝ) : TwoBandMatrix := !![0, q * t'; q * t', 0]

/-- The two current insertions are taken between the occupied and empty
spectral projectors of the same Hamiltonian. -/
theorem uniform_band_weight {m : ℝ} (hm : 0 < m) (q t t' : ℝ) :
    (twoBandProjector false m t * uniformBandCurrent q t' *
      twoBandProjector true m t * uniformBandCurrent q t').trace =
    ((q^2*t'^2*m^2 / twoBandGap m t ^ 2 : ℝ) : ℂ) := by
  have hE := Complex.ofReal_ne_zero.mpr (twoBand_gap_pos hm t).ne'
  have hSq : (twoBandGap m t : ℂ)^2 = (m:ℂ)^2+(t:ℂ)^2 := by exact_mod_cast twoBand_gap_sq m t
  rw [Matrix.trace, Fin.sum_univ_two]
  simp [twoBandProjector, uniformBandCurrent]
  field_simp [hE]
  ring_nf
  rw [hSq]
  ring

end UV.SectorPlane

namespace UV.HeatTail

private theorem tail_pos {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ioi s, ENNReal.ofReal (1/t^2)) = (ENNReal.ofReal s)⁻¹ := by
  have eq : (∫⁻ t in Ioi s, ENNReal.ofReal (1/t^2)) =
      ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ (-(2:ℝ))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Real.rpow_neg (hs.le.trans ht.le), Real.rpow_two, one_div]
  rw [eq, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hs)]
  · rw [integral_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) hs]
    norm_num
    rw [Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hs]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hs.le.trans ht.le) _

theorem tail {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ t in Ioi s, ENNReal.ofReal (1/t^2)) = (ENNReal.ofReal s)⁻¹ := by
  rcases hs.eq_or_lt with e|h
  · subst s
    rw [ENNReal.ofReal_zero, ENNReal.inv_zero]
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    have hp : 0 < (r:ℝ)+1 := by positivity
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi (inv_pos.mpr hp).le))
    rw [tail_pos (inv_pos.mpr hp), ENNReal.ofReal_inv_of_pos hp, inv_inv,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact tail_pos h

/-- Arbitrary joint law, including an atom at the common zero. The two
durations need not be independent. -/
theorem joint_duration (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (h : ∀ᵐ x ∂ν, 0 ≤ x.1 + x.2) :
    (∫⁻ x, (ENNReal.ofReal (x.1 + x.2))⁻¹ ∂ν) =
      ∫⁻ t in Ioi (0:ℝ), ν {x | x.1 + x.2 ≤ t} * ENNReal.ofReal (1/t^2) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 + p.1.2 ≤ p.2}
  let F := S.indicator (fun p => ENNReal.ofReal (1/p.2^2))
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have hF : Measurable F := Measurable.indicator (by fun_prop) hS
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have e := (lintegral_prod (μ := ν) (ν := μ) F hF.aemeasurable).symm.trans
    (lintegral_prod_symm F hF.aemeasurable)
  refine Eq.trans ?_ (e.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [h] with x hx
    change _ = ∫⁻ t, (Ici (x.1+x.2)).indicator (fun t => ENNReal.ofReal (1/t^2)) t ∂μ
    rw [lintegral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici]
    rcases hx.eq_or_lt with h0|hp
    · rw [← h0, inter_eq_self_of_subset_right Ioi_subset_Ici_self, tail le_rfl]
    · rw [inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr hp),
        ← restrict_Ioi_eq_restrict_Ici, tail hp.le]
  · apply lintegral_congr
    intro t
    change (∫⁻ x, {x : ℝ × ℝ | x.1+x.2 ≤ t}.indicator
      (fun _ => ENNReal.ofReal (1/t^2)) x ∂ν) = _
    rw [lintegral_indicator (measurableSet_le (by fun_prop) measurable_const),
      setLIntegral_const, mul_comm]

end UV.HeatTail
