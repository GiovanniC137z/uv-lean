import UV.HeatLinkGraphDepth
import UV.RelativeChordEndpoint

/-! Bare graphs of the relative Wilson chord at one shared depth.
The inverse on every charged leg has zero heat width, while every
positive-order contact uses the geometric Wilson width. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Real UV.SectorPlane
namespace UV.HeatLinkMarks
set_option maxHeartbeats 1100000

theorem relative_chord_free_leg {m : ℝ} (hm : 0 < m) (k : OSFourSpace) :
    propagator m 0 k = freeDiracPropagator m k := by
  simpa [propagator] using
    (locked_free_inverse hm 0 (UV.HeatMaxwell.heatSectorCoordinates.symm k)).1

/-- Subtracting the field-independent reference preserves every positive
mixed derivative in a finite family of external probe parameters. -/
theorem relative_chord_endpoint_marks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : NormalReciprocalBasis) (σ e : ℝ) (A : E → OSFourSpace → OSFourSpace)
    (x y : OSFourSpace) (j : ℕ) (v : E) :
    iteratedFDeriv ℝ (j+1) (fun u => UV.RelativeSoft.relativeChordEndpoint b σ e (A u) x y) v =
      iteratedFDeriv ℝ (j+1) (fun u => endpointSpin b σ e (A u) x y) v := by
  let c := endpointSpin b σ 0 (fun _ => 0) x y
  have h (u : E) : endpointSpin b σ 0 (A u) x y = c := by simp [c,endpointSpin,chordPhase]
  simp only [UV.RelativeSoft.relativeChordEndpoint,h]
  simp only [iteratedFDeriv_succ_eq_comp_right,fderiv_sub_const]

private theorem radius_cost {κ α r C : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hr : 0 < r)
    (hr1 : r ≤ 1) (hC : 0 ≤ C) (l p v : ℕ) :
    C*(sqrt (κ*r^α))^v*(((min (sqrt (κ*r^α)) 1)^4)⁻¹)^l*(((min r 1)^2)⁻¹)^p ≤
      C*(sqrt κ)^v*(((min (sqrt κ) 1)^4)⁻¹)^l*r^(-(2*α*l+2*p)) := by
  let a := min (sqrt κ) 1
  have ha : 0 < a := lt_min (sqrt_pos.mpr hκ) zero_lt_one
  let t := sqrt (r^α)
  have hpow := rpow_pos_of_pos hr α
  have ht : 0 < t := sqrt_pos.mpr hpow
  have ht1 : t ≤ 1 := sqrt_le_one.mpr (rpow_le_one hr.le hr1 hα.le)
  have hwidth : sqrt (κ*r^α) = sqrt κ*t := sqrt_mul hκ.le _
  have hmin : a*t ≤ min (sqrt κ*t) 1 := le_min
    (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
    (mul_le_one₀ (min_le_right _ _) ht.le ht1)
  have hinv : ((min (sqrt κ*t) 1)^4)⁻¹ ≤ (a^4)⁻¹*(t^4)⁻¹ := by
    rw [←mul_inv,←mul_pow]
    exact inv_anti₀ (pow_pos (mul_pos ha ht) _) (pow_le_pow_left₀ (mul_pos ha ht).le hmin _)
  have ht4 : t^4=(r^α)^2 := by
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt hpow.le]
  have hcost : ((t^4)⁻¹)^l*((r^2)⁻¹)^p = r^(-(2*α*l+2*p)) := by
    rw [ht4,rpow_def_of_pos hr,←exp_nat_mul,←exp_neg,←exp_nat_mul,
      show r^2=exp (2*log r) by rw [two_mul,exp_add,exp_log hr,pow_two],
      ←exp_neg,←exp_nat_mul,←exp_add,rpow_def_of_pos hr]
    congr 1; ring
  rw [hwidth,min_eq_left hr1]
  calc
    _ ≤ C*(sqrt κ)^v*((a^4)⁻¹*(t^4)⁻¹)^l*((r^2)⁻¹)^p := by
      gcongr
      exact mul_le_of_le_one_right (sqrt_nonneg _) ht1
    _ = _ := by rw [mul_pow,←hcost]; ring

/-- The polynomial cost of the mode sum at a shared radius. The
constant is uniform in the probes and the assignments in the routing. -/
theorem relative_chord_graph_bound (b : NormalReciprocalBasis) {m κ α : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hα : 0 < α) (G : Shape) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : Routing G b) (r : ℝ), 0 < r → r ≤ 1 →
      let f := R.termAtWidths m 0 (sqrt (κ*r^α)) r
      Summable (fun z => ‖f z‖) ∧
        (∑' z, ‖f z‖) ≤ B*r^(-(2*α*G.cycles+2*G.photons)) := by
  obtain ⟨C,hC,H⟩ := routed_graph_absolute_at_widths (fun _ => 0) b hm G
  refine ⟨C*(sqrt κ)^G.extraMarks*(((min (sqrt κ) 1)^4)⁻¹)^G.cycles,by positivity,?_⟩
  intro R r hr hr1
  dsimp only
  have hs := H R (sqrt (κ*r^α)) r (sqrt_pos.mpr (mul_pos hκ (rpow_pos_of_pos hr α))) hr
  exact ⟨hs.1,hs.2.trans (radius_cost hκ hα hr hr1 hC ..)⟩

/-- Fubini integrability of the complex graph on the product of the
single depth sample and all independent torus momentum sums. Only the
displayed inverse moment is required for a given graph. -/
theorem relative_chord_shared_depth {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SFinite μ] {G b} (R : Routing G b) {m κ α : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hα : 0 < α) (r : Y → ℝ)
    (hr : Measurable r) (hp : ∀ y, 0 < r y) (hr1 : ∀ y, r y ≤ 1)
    (moment : Integrable (fun y => (r y)^(-(2*α*G.cycles+2*G.photons))) μ) :
    Integrable (fun q : Y × G.Modes b =>
      R.termAtWidths m 0 (sqrt (κ*(r q.1)^α)) (r q.1) q.2) (μ.prod count) := by
  let s := fun y => sqrt (κ*(r y)^α)
  have hs : Measurable s := continuous_sqrt.measurable.comp (measurable_const.mul (hr.pow_const α))
  have hsp (y) : 0 < s y := sqrt_pos.mpr (mul_pos hκ (rpow_pos_of_pos (hp y) α))
  let F := fun q : Y × G.Modes b => R.termAtWidths m 0 (s q.1) (r q.1) q.2
  have hF : Measurable F := measurable_from_prod_countable_left (fun z =>
    routed_term_widths_param R hm (w := fun _ => 0) measurable_const hs hsp hr z)
  obtain ⟨B,_,H⟩ := relative_chord_graph_bound b hm hκ hα G
  have hi (y) : Integrable (fun z => F (y,z)) count :=
    integrable_count_iff.mpr (H R (r y) (hp y) (hr1 y)).1
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hi,(moment.const_mul B).mono' ?_ (ae_of_all _ fun y => ?_)⟩
  · exact (hF.norm.stronglyMeasurable.integral_prod_right' (ν := count)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [integral_countable' (hi y).norm,measureReal_def,count_singleton,
      ENNReal.toReal_one,one_smul] using (H R (r y) (hp y) (hr1 y)).2

end UV.HeatLinkMarks
