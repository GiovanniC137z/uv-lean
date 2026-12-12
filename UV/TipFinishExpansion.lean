import UV.TipFinishSample
import UV.TipWilsonCell

/-! Exponential mixing of the actual finite-horizon laws. The time
coordinate may affect the entire sampled history, but every marked
marginal is exactly the same normalized neutral law. -/
noncomputable section
namespace UV.SeamResummed.DurationSample
open MeasureTheory ProbabilityTheory Set Filter Real UV.OpticalPairVolume UV.NeutralTipCharge
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipPair
open scoped Topology ENNReal ComplexInnerProductSpace

/-- All moving-horizon path estimates are derived from the explicit
neutral preparation, with polynomial growth before the time integral. -/
theorem sample_charge_expansion {m d κ : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ) :
    StationaryChargeExpansion (sampleLaw hk) m (cost d) (chordConstant κ (neutralTipValue^2)) := by
  obtain ⟨prob,hρ,nn,⟨B,hB,bounded⟩,tip⟩ := neutral_density_data
  letI := stationary_duration_probability hm
  letI := prob
  let η := (stationaryDuration m).prod (sampleLaw hk)
  let A := cost d
  have ma : Measurable (cubicChord d) := heat_chord_measurable hd (by positivity)
  obtain ⟨_,_,nc,_,_,_⟩ := heat_chord_bounds hd
  have mA : Measurable A := measurable_cost hd
  have nA (p) : 0 ≤ A p := add_nonneg (nc _ _) (gauss_bound hd p).1
  have cb (t : ℝ) : η.real {p | t < cubicChord d (initial p)} =
      ((quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ)).real {x | t < cubicChord d x} := by
    rw [←initial_law hk hm,map_measureReal_apply mi (measurableSet_lt measurable_const ma)]
    rfl
  have tail := cubic_chord_tail hd hk hρ (fun b _ => nn b) hB bounded tip
  have trueTail := tenth_tail_add_coulomb η (cubicChord d ∘ initial) (gauss d)
    (fun p => (gauss_bound hd p).1) (by norm_num : (10:ℝ)<11)
    (by simpa using gauss_moment hm hd hk) (by simpa only [Function.comp_apply,cb] using tail)
  have h0 := actual_neutral_tip.1
  let F := stationaryHopIntegral (sampleLaw hk) m A
  let L := fun u : ℝ => ∫ x, exp (-(u*A x)) ∂η
  let mass := 1/(2*m)
  have cap (u : ℝ) (hu : 0 ≤ u) (p) : exp (-(u*A p)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu (nA p)))
  have integ (u : ℝ) (hu : 0 ≤ u) : Integrable (fun p => exp (-(u*A p))) η := by
    apply Integrable.of_bound (by fun_prop) 1 (.of_forall fun p => ?_)
    simpa only [Real.norm_of_nonneg (exp_pos _).le] using cap u hu p
  have idF (u : ℝ) (hu : 0 ≤ u) : F u = mass * L u := by
    rw [show L u = ∫ t, ∫ x, exp (-(u*A (t,x))) ∂sampleLaw hk ∂stationaryDuration m from integral_prod _ (integ u hu)]
    exact stationary_time_integral hm _
  have jet (k : ℕ) : EqOn (iteratedDerivWithin k F (Ici 0))
      (fun u => mass * iteratedDerivWithin k L (Ici 0) u) (Ici 0) := by
    induction k with
    | zero => exact fun _ hu => idF _ hu
    | succ k ih =>
      intro u hu
      change iteratedDerivWithin (k+1) _ _ u = mass * iteratedDerivWithin (k+1) L _ u
      simp only [iteratedDerivWithin_succ]
      rw [derivWithin_congr ih (ih hu), derivWithin_const_mul_field]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    have mp : 0 < mass := by dsimp [mass]; positivity
    have leone : L u ≤ 1 := by
      simpa using integral_mono (integ u hu) (integrable_const (1:ℝ)) (cap u hu)
    rw [show stationaryHopIntegral (sampleLaw hk) m A u = mass * L u from idF u hu]
    exact ⟨integ u hu, mul_pos mp (integral_exp_pos (integ u hu)), mul_le_of_le_one_right mp.le leone, rfl⟩
  · intro k hj
    exact (jet k left_mem_Ici).trans (congrArg (mass * ·) (laplace_charge_jet η mA nA trueTail k hj))
  · have scaled := (charge_log_coefficient η mA nA trueTail).const_mul mass
    have coeff : mass * (chordConstant κ (neutralTipValue^2) / (Nat.factorial 9:ℝ)) =
        chordConstant κ (neutralTipValue^2) / (2*m*(Nat.factorial 9:ℝ)) := by dsimp [mass]; ring
    rw [coeff] at scaled
    apply scaled.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change _ = (F u - mass * chargeMomentPolynomial η A u)/_
    rw [idF u (mem_Ioi.mp hu).le]
    dsimp only [L]
    ring
  · have scaled := (positive_tail_twentieth_order η mA nA (by unfold chordConstant; positivity)
        trueTail).const_mul_atTop (show 0 < mass by dsimp [mass]; positivity)
    apply scaled.congr
    intro e
    change _ = (F _ - mass * chargeMomentPolynomial η A _)/_
    rw [idF _ (sq_nonneg e)]
    dsimp only [L]
    ring

end UV.SeamResummed.DurationSample
