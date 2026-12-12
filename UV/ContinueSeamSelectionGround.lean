import UV.ContinueSeamAngularTransfer
import UV.MovingVisitMoments
import UV.NeutralTipGroundCharge

/-! The actual lowest charged radial mode for the seam metric whose
relative character has angular energy 2q²/r⁸. The unitarized radial
coordinate retains the original quartic weight. -/

noncomputable section

namespace UV.SeamAngular

open Real MeasureTheory Set Filter UV.CollarEigenmode UV.MovingChargedDepth
open scoped ENNReal

def seamPairScale (q : ℤ) : ℝ := Real.sqrt 2 * |(q : ℝ)| / 3

theorem seam_pair_scale_pos {q : ℤ} (hq : q ≠ 0) : 0 < seamPairScale q := by
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold seamPairScale
  exact div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) (abs_pos.2 hn)) (by norm_num)

theorem seam_pair_radial_potential (q : ℤ) (r : ℝ) :
    UV.CollarEigenmode.potential (3 * seamPairScale q) r = 2 / r ^ 2 + 2 * (q : ℝ) ^ 2 / r ^ 8 := by
  have hc : (3 * seamPairScale q) ^ 2 = 2 * (q : ℝ) ^ 2 := by
    have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 3 * seamPairScale q = √(2 : ℝ) * |(q : ℝ)| by unfold seamPairScale; ring,
      mul_pow, hs, sq_abs]
  simp only [UV.CollarEigenmode.potential, hc]

private theorem seam_ground_radius_probability {q E : ℝ} {u g : ℝ → ℝ}
    (h : NormalizedDirichletMode q E u g) : IsProbabilityMeasure (radialLaw u) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hI : Integrable (fun r => u r ^ 2) μ := by
    by_contra hbad
    exact one_ne_zero (h.normalized.symm.trans (integral_undef hbad))
  constructor
  rw [radialLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun r => sq_nonneg _)]
  rw [h.normalized, ENNReal.ofReal_one]

private theorem seam_inverse_power_cost {r n : ℝ} (hr : 0 < r) (hn : 0 ≤ n) :
    r ^ (-n) ≤ exp ((2 * n / 3) * r ^ (-(3 / 2) : ℝ)) := by
  have hl := (Real.log_le_sub_one_of_pos (rpow_pos_of_pos hr (-(3 / 2) : ℝ))).trans
    (sub_le_self _ zero_le_one)
  rw [rpow_def_of_pos hr, exp_le_exp]
  calc
    log r * -n = (2 * n / 3) * log (r ^ (-(3 / 2) : ℝ)) := by rw [log_rpow hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem seam_inverse_moments {u : ℝ → ℝ}
    (H : ∀ b : ℝ, 0 ≤ b → Integrable (fun r => exp (b * r ^ (-(3 / 2) : ℝ))) (radialLaw u))
    (n : ℝ) (hn : 0 ≤ n) : Integrable (fun r => r ^ (-n)) (radialLaw u) := by
  apply (H (2 * n / 3) (by positivity)).mono' (by fun_prop : Measurable (fun r : ℝ => r ^ (-n))).aestronglyMeasurable
  have hs : ∀ᵐ r ∂radialLaw u, r ∈ Ioc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs] with r hr
  rw [Real.norm_of_nonneg (rpow_nonneg hr.1.le _)]
  exact seam_inverse_power_cost hr.1 hn

/-- This is the lowest normalized mode of the actual charged-pair
Friedrichs radial comparison, with effective charge √2|q|. Every inverse
moment follows from the same mode. -/
theorem seam_pair_charged_ground {q : ℤ} (hq : q ≠ 0) :
    let c := seamPairScale q
    let E := ‖UV.CollarEigenmode.greenOperator (seam_pair_scale_pos hq)‖⁻¹
    ∃ u g : ℝ → ℝ, NormalizedDirichletMode (3 * c) E u g ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < u r) ∧ IsProbabilityMeasure (radialLaw u) ∧
      (∀ b : ℝ, 0 ≤ b → Integrable (fun r => exp (b * r ^ (-(3 / 2) : ℝ))) (radialLaw u)) ∧
      ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u) := by
  intro c E
  have hc := seam_pair_scale_pos hq
  obtain ⟨u, g, hU, hp⟩ := UV.CollarEigenmode.lowest_positive_mode hc
  have he (r : ℝ) : UV.HeatLinkGround.potential 4 (3 * c) r =
      UV.CollarEigenmode.potential (3 * c) r := by
    unfold UV.HeatLinkGround.potential UV.CollarEigenmode.potential
    norm_num only [rpow_ofNat]
    ring
  have hcost := radial_cost (q := 3 * c) (by dsimp [c]; positivity) u g hU.cont hU.zero hp hU.first
    (fun r hr => he r ▸ hU.second r hr)
  exact ⟨u, g, hU, hp, seam_ground_radius_probability hU, hcost, seam_inverse_moments hcost⟩

/-- The transformed lowest charged mode u = r²vq has all the mixed
original radial moments r⁴ v₀ vq, using the actual neutral wave. -/
theorem seam_pair_mixed_ground_moments {j E : ℝ} {u g : ℝ → ℝ}
    (hU : NormalizedDirichletMode j E u g)
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ 4 * r ^ (-(n : ℝ) / 2) *
      |UV.OpticalCurrentCone.neutralProfile r * (u r / r ^ 2)|) (Ioo 0 1) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hsame : ν = μ := restrict_Ioo_eq_restrict_Ioc
  have hun : AEStronglyMeasurable u μ :=
    (hU.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd : AEMeasurable (fun r => ENNReal.ofReal (u r ^ 2)) μ :=
    (hun.aemeasurable.pow_const 2).ennreal_ofReal
  have hv := hmom (n : ℝ) (Nat.cast_nonneg _)
  rw [radialLaw, integrable_withDensity_iff_integrable_smul₀' hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hv
  have hq : Integrable (fun r => (r ^ (-(n : ℝ) / 2) * u r) ^ 2) μ := by
    apply hv.congr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_pow]
    have he : (r ^ (-(n : ℝ) / 2)) ^ 2 = r ^ (-(n : ℝ)) := by
      calc
        _ = (r ^ (-(n : ℝ) / 2)) ^ (2 : ℝ) := by norm_cast
        _ = _ := by rw [← Real.rpow_mul hr.1.le, show -(n : ℝ) / 2 * 2 = -(n : ℝ) by ring]
    rw [he]
    ring
  have hV := UV.OpticalCurrentCone.neutral_profile_normalized
  have h0 : Integrable (fun r : ℝ => (r ^ 2 * UV.OpticalCurrentCone.neutralProfile r) ^ 2) ν := by
    change Integrable (fun r : ℝ => (r ^ 2 * UV.OpticalCurrentCone.neutralProfile r) ^ 2)
      UV.OpticalCurrentCone.interior
    convert hV.2.2.2.1 using 1
    funext r
    ring
  have h0L := (memLp_two_iff_integrable_sq ((measurable_id.pow_const 2).mul hV.1).aestronglyMeasurable).2 h0
  have hqL : MemLp (fun r => r ^ 2 * r ^ (-(n : ℝ) / 2) * (u r / r ^ 2)) 2 ν := by
    rw [hsame]
    have hM : MemLp (fun r : ℝ => r ^ (-(n : ℝ) / 2) * u r) 2 μ := (memLp_two_iff_integrable_sq
      ((measurable_id.pow_const (-(n : ℝ) / 2)).aestronglyMeasurable.mul hun)).2 hq
    apply MemLp.ae_eq _ hM
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    field_simp [hr.1.ne']
  exact seam_mixed_radial_moment n UV.OpticalCurrentCone.neutralProfile (fun r => u r / r ^ 2) h0L hqL

end UV.SeamAngular
