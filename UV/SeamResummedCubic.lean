import UV.NeutralTipMaxwellCharge
import UV.SeamResummedTimes

/-! Application to physical cubic-torus Maxwell chords. The comparison
measure for a pair of radii has density proportional to r⁴s⁴, independently
of the stationary ground function; it need not be the stationary pair law. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Filter Set Real Finset UV.NeutralTipMaxwell UV.NeutralTipCharge
open scoped Topology NNReal

def cubicChord (d : ℝ) : ℝ × HeatStepSpace → ℝ := Function.uncurry (heatChord d ((2*π/d)^3))

def chordConstant (κ ρ₀ : ℝ) : ℝ := ρ₀ * (10395*(2*κ)^5) / (5*(16*π)^10)

/-- Exact one-chord tail for the torus Maxwell mode sum, using the Gaussian
heat-step law and the normalized quartic radial weight with the given tip. -/
theorem cubic_chord_tail {d κ : ℝ} (hd : 0 < d) (hk : 0 < κ)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0 < r → 0 ≤ ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {ρ₀ B : ℝ} (hB : 0 ≤ B)
    (bounded : ∀ r, 0 < r → |ρ r| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀)) :
    Tendsto (fun t : ℝ => t^10 * ((quarticRadiusLaw ρ).prod (heatStepLaw κ)).real {p | t < cubicChord d p})
      atTop (𝓝 (chordConstant κ ρ₀)) := by
  letI := heat_step_probability hk
  let A := heatChord d ((2*π/d)^3)
  have ma := heat_chord_measurable hd (by positivity : 0 < (2*π/d)^3)
  obtain ⟨C,hC,nn,short,long,err⟩ := heat_chord_bounds hd
  obtain ⟨K,mom⟩ := chord_twelfth_heat_moment hk (by positivity : 0 < (2*π/d)/2) hC A ma nn short long
  have hK : 0 ≤ K := (integral_nonneg (fun y => by positivity : ∀ y : HeatStepSpace,
    0 ≤ (sqrt (1:ℝ)*A 1 y)^12) (μ:=heatStepLaw κ)).trans (mom 1 zero_lt_one le_rfl).2
  have allmom (r : ℝ) (hr : 0 < r) : Integrable (fun y => (sqrt r*A r y)^12) (heatStepLaw κ) ∧
      (∫ y, (sqrt r*A r y)^12 ∂heatStepLaw κ) ≤ K := by
    by_cases h : r ≤ 1
    · exact mom r hr h
    · have h' : r ∉ Ioc (0:ℝ) 1 := fun hr => h hr.2
      simp [A,heatChord,h',hK]
  have L := one_hop_radial_tail (heatStepLaw κ) continuous_norm.measurable norm_nonneg hρ hB bounded tip A ma
    (fun r _ => nn r) (Eventually.of_forall fun y => by
      obtain ⟨k,hy⟩ := err y
      exact chord_tip_with_log_error (norm_nonneg y) (fun r => A r y) k hy) allmom
  rw [heat_step_expected_tenth hk] at L
  exact L.congr fun t => congrArg (t^10*·) (quartic_product_tail (heatStepLaw κ) hρ hn A ma t).symm

/-- A finite asymptotic coefficient bounds the scaled tail at all positive
thresholds, including those below one used in the h²¹ estimate. -/
theorem uniform_tenth_budget {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (A : S → ℝ) {D : ℝ}
    (lim : Tendsto (fun t : ℝ => t^10 * μ.real {p | t < A p}) atTop (𝓝 D)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t^10 * μ.real {p | t < A p} ≤ C := by
  obtain ⟨L,large⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show D<D+1 by linarith)))
  refine ⟨max (D+1) (L^10),fun t ht => ?_⟩
  by_cases h : L ≤ t
  · exact (large t h).le.trans (le_max_left ..)
  · exact ((mul_le_of_le_one_right (pow_nonneg ht.le 10) measureReal_le_one).trans
      (pow_le_pow_left₀ ht.le (le_of_not_ge h) 10)).trans (le_max_right ..)

/-- Flat quartic comparison density 5r⁴ on the unit radial interval. -/
def flatProfile (r : ℝ) : ℝ := (Iic (1:ℝ)).indicator (fun _ => 5) r

private theorem flat_meas : Measurable flatProfile := measurable_const.indicator measurableSet_Iic

private theorem flat_nonneg (r : ℝ) : 0 ≤ flatProfile r := indicator_nonneg (fun _ _ => by norm_num) _

private theorem flat_integrand (r : ℝ) : r^4 * flatProfile r = (Iic (1:ℝ)).indicator (fun x => 5*x^4) r := by
  by_cases h : r ∈ Iic (1:ℝ) <;> simp [flatProfile,h,mul_comm]

instance flat_probability : IsProbabilityMeasure (quarticRadiusLaw flatProfile) := by
  apply normalized_quartic_radius (fun r _ => flat_nonneg r)
  · simp_rw [flat_integrand]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
    have com : Ioi (0:ℝ) ∩ Iic 1 = Set.Ioc 0 1 := rfl
    rw [inter_comm, com]
    exact (continuous_const.mul (continuous_id.pow 4)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · simp_rw [flat_integrand]
    rw [setIntegral_indicator measurableSet_Iic]
    change (∫ r in Set.Ioc (0:ℝ) 1, 5*r^4) = 1
    rw [←intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, integral_pow]
    norm_num

private theorem flat_limit : Tendsto flatProfile (𝓝[>] 0) (𝓝 5) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s:=Ioi _))] with r hr
  simp [flatProfile, hr.le]

private theorem flat_budget {d κ : ℝ} (hd : 0 < d) (hk : 0 < κ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t^10 *
      ((quarticRadiusLaw flatProfile).prod (heatStepLaw κ)).real {p | t < cubicChord d p} ≤ C := by
  letI := heat_step_probability hk
  apply uniform_tenth_budget
  apply cubic_chord_tail hd hk flat_meas (fun r _ => flat_nonneg r) (by norm_num : (0:ℝ) ≤ 5) _ flat_limit
  intro r _
  by_cases h : r ∈ Iic (1:ℝ) <;> simp [flatProfile,h]


/-- Given the stationary one-time radial/heat laws, the two-time comparison,
and the covariance-norm realization of the individual chords, the fixed-hop
tail and its time-uniform budget follow for the actual cubic-torus variance.
The budget constant is chosen before the path law, hop count, and currents. -/
theorem cubic_fixed_hop_bounds {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {d κ : ℝ} (hd : 0 < d) (hk : 0 < κ)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hn : ∀ r, 0 < r → 0 ≤ ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {ρ₀ B : ℝ} (hB : 0 ≤ B)
    (bounded : ∀ r, 0 < r → |ρ r| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀)) (M : ℝ) :
    let law := (quarticRadiusLaw ρ).prod (heatStepLaw κ)
    let ref := (quarticRadiusLaw flatProfile).prod (heatStepLaw κ)
    ∃ C : ℝ, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (h : ℕ), 0 < h →
      ∀ (P : Fin h → Ω → ℝ × HeatStepSpace) (X : Fin h → Ω → E) (G : Ω → ℝ),
      (∀ i, Measurable (P i)) → (∀ i, μ.map (P i) = law) →
      (∀ i j, i ≠ j → ∃ K : ℝ≥0, μ.map (fun ω => (P i ω, P j ω)) ≤ K • ref.prod ref) →
      (∀ i ω, halfEnergy (X i) ω = cubicChord d (P i ω)) →
      (∀ ω, 0 ≤ G ω) → Integrable (fun ω => G ω^11) μ → (∫ ω, G ω^11 ∂μ) ≤ M →
      let cost := fun ω => halfEnergy (fun ω => ∑ i, X i ω) ω + G ω
      Tendsto (fun t : ℝ => t^10 * μ.real {ω | t < cost ω}) atTop (𝓝 ((h:ℝ)*chordConstant κ ρ₀)) ∧
        ∀ t : ℝ, 1 ≤ t → t^10 * μ.real {ω | t < cost ω} ≤ C*(h:ℝ)^21 := by
  intro law ref
  letI := heat_step_probability hk
  have physical := cubic_chord_tail hd hk hρ hn hB bounded tip
  obtain ⟨C,onebd⟩ := uniform_tenth_budget law (cubicChord d) physical
  obtain ⟨R,refbd⟩ := flat_budget hd hk
  refine ⟨2^10*C+2^11*M,?_⟩
  intro μ _ h hp P X G meas marginal pair observable posG intG moment cost
  have mch : Measurable (cubicChord d) := heat_chord_measurable hd (by positivity)
  have eq (t : ℝ) (i) : {ω | t < halfEnergy (X i) ω} = (P i) ⁻¹' {p | t < cubicChord d p} := by
    ext ω; exact congrArg (t < ·) (observable i ω) |>.to_iff
  have laws (i) (t : ℝ) : μ.real {ω | t < halfEnergy (X i) ω} = law.real {p | t < cubicChord d p} := by
    rw [eq, ←map_measureReal_apply (meas _) (measurableSet_lt measurable_const mch), marginal]
  have mx (i) : Measurable (fun ω => ‖X i ω‖) := by
    have m := (measurable_const.mul (mch.comp (meas i))).sqrt (f:=fun ω => 2 * cubicChord d (P i ω))
    convert m using 1
    ext ω
    rw [←observable, halfEnergy]
    rw [mul_div_cancel₀ _ (by norm_num), sqrt_sq (norm_nonneg _)]
  constructor
  · have one (i) := physical.congr (fun t => congrArg (t^10*·) (laws i t).symm)
    have anti (i j) (ij : i ≠ j) : Tendsto (fun t : ℝ => t^10 * μ.real
        ({ω | t < cubicChord d (P i ω)} ∩ {ω | t < cubicChord d (P j ω)})) atTop (𝓝 0) := by
      obtain ⟨K,comp⟩ := pair i j ij
      exact negligible_pair_of_twentieth_bound
        (fun t => (show 0 ≤ μ.real ({ω | t < cubicChord d (P i ω)} ∩ {ω | t < cubicChord d (P j ω)}) from measureReal_nonneg))
        (fun _ ht => pair_twentieth_bound μ ref (P i) (P j) (meas i) (meas j) _ mch K comp refbd ht)
    have rint : Integrable (fun ω => G ω^(11:ℝ)) μ := by simpa using intG
    have H := finite_energy_add_coulomb_tail μ univ X (fun _ => chordConstant κ ρ₀) mx one (fun i j ij => by
      simpa only [eq] using anti i j ij) G posG rint
    simpa using H
  · have nonempty : (univ : Finset (Fin h)).Nonempty := ⟨⟨0,hp⟩, mem_univ _⟩
    intro t ht
    apply finite_energy_add_coulomb_budget μ hp (fun ω => halfEnergy (fun ω => ∑ i, X i ω) ω) G _ posG intG moment ht
    intro v vp
    have H := finite_energy_budget μ univ nonempty X C (fun i _ t ht => (laws i t).symm ▸ onebd t ht) vp
    simpa using H

end UV.SeamResummed
