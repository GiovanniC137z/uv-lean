import UV.ChargedRadialHeat

/-! Normalizing the thermal mixture of the classical Green spectrum, then
using the same midpoint and the same two-transition return at every order. -/

noncomputable section
open MeasureTheory Set Real UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ENNReal
namespace UV.ChargedBridge

def heatMidpoints {ι : Type*} (β : ℝ) (energy : ι → ℝ) (u : ι → ℝ → ℝ) : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (exp (-β*energy i)) • midpointLaw (u i)

def normalizeLaw (μ : Measure ℝ) : Measure ℝ := (μ univ)⁻¹ • μ

private theorem radial_cost_identity {J : AngularCharge} {E p : ℝ} {u g : ℝ → ℝ}
    (h : NormalizedDirichletMode (J:ℤ) E u g) (hp : 0 < p) :
    (∫⁻ r, ENNReal.ofReal (r^(-p)) ∂midpointLaw u) = ENNReal.ofReal (radiusCost p u) ∧
    1 ≤ radiusCost p u := by
  have hE : 0 ≤ E := by linarith only [h.energy_floor,sq_nonneg ((J:ℤ):ℝ)]
  have hi := charged_mode_inverse_integrable (by exact_mod_cast J.property) hE hp h.cont h.zero h.first h.second h.normalized
  constructor
  · have hm : AEMeasurable (fun r => ENNReal.ofReal (u r^2)) radialMeasure :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((h.cont.pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
    rw [midpointLaw,lintegral_withDensity_eq_lintegral_mul₀ hm (by fun_prop),radiusCost,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun r => mul_nonneg (rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [Pi.mul_apply,abs_of_pos hr.1,ENNReal.ofReal_mul (rpow_nonneg hr.1.le _)]
    exact mul_comm _ _
  · rw [←h.normalized]
    apply setIntegral_mono_on ((h.cont.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi measurableSet_Ioc
    intro r hr
    rw [abs_of_pos hr.1]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr hp.le))

private theorem generic_heat_return {ι : Type*} [Nonempty ι] (J : ι → AngularCharge) {β : ℝ}
    (E : ι → ℝ) (u g : ι → ℝ → ℝ) (h : ∀ i, NormalizedDirichletMode (J i : ℤ) (E i) (u i) (g i))
    (cost : ∀ p : ℝ, 0 < p → Summable (fun i => exp (-β*E i)*radiusCost p (u i))) :
    let μ := heatMidpoints β E u
    let ρ := normalizedDuration (normalizeLaw μ)
    0 < μ univ ∧ μ univ < ⊤ ∧ IsProbabilityMeasure (normalizeLaw μ) ∧
    IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
    (∀ p : ℝ, 0 < p → (∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (L^(-p)) ∂ρ) < ⊤) ∧
    ∀ n : ℕ, (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂ρ) < ⊤ := by
  let μ := heatMidpoints β E u
  let Z := ∑' i, exp (-β*E i)
  have hs : Summable (fun i => exp (-β*E i)) := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun i => le_mul_of_one_le_right (exp_pos _).le (radial_cost_identity (h i) zero_lt_one).2) (cost 1 zero_lt_one)
  have hmass : μ univ = ENNReal.ofReal Z := by
    change (heatMidpoints β E u) univ = ENNReal.ofReal (∑' i, exp (-β*E i))
    rw [heatMidpoints,Measure.sum_apply _ MeasurableSet.univ]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) hs]
    apply tsum_congr
    intro i
    letI := midpoint_probability (h i).cont (h i).normalized
    simp
  have hpos : 0 < μ univ := by
    rw [hmass,ENNReal.ofReal_pos]
    exact hs.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  have hfin : μ univ < ⊤ := hmass ▸ ENNReal.ofReal_lt_top
  have hprob : IsProbabilityMeasure (normalizeLaw μ) := ⟨by
    simp only [normalizeLaw,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne⟩
  letI := hprob
  have hsupport : ∀ᵐ r ∂normalizeLaw μ, r ∈ Ioc (0:ℝ) 1 := by
    apply Measure.ae_smul_measure
    apply (Measure.ae_sum_iff' measurableSet_Ioc).mpr
    intro i
    apply Measure.ae_smul_measure
    exact (withDensity_absolutelyContinuous radialMeasure _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hmoment (p : ℝ) (hp : 0 < p) :
      (∫⁻ r, ENNReal.ofReal (r^(-p)) ∂normalizeLaw μ) < ⊤ := by
    rw [normalizeLaw,lintegral_smul_measure,smul_eq_mul]
    apply ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hpos.ne').lt_top
    rw [show μ = heatMidpoints β E u from rfl,heatMidpoints,lintegral_sum_measure]
    have eq : (∑' i, ∫⁻ r, ENNReal.ofReal (r^(-p)) ∂(ENNReal.ofReal (exp (-β*E i)) • midpointLaw (u i))) =
        ENNReal.ofReal (∑' i, exp (-β*E i)*radiusCost p (u i)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (exp_pos _).le (zero_le_one.trans (radial_cost_identity (h i) hp).2)) (cost p hp)]
      exact tsum_congr fun i => by rw [lintegral_smul_measure,smul_eq_mul,(radial_cost_identity (h i) hp).1,ENNReal.ofReal_mul (exp_pos _).le]
    exact eq.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hpos,hfin,hprob,midpoint_normalized_wilson _ (fun p hp => (shared_midpoint_iff _ hsupport hp).mpr ?_)⟩
  simpa only [neg_mul] using hmoment (2*p) (mul_pos (by norm_num) hp)

private theorem basis_nonempty (J : AngularCharge) (b : ChargedBasis J) : Nonempty b.index := by
  by_contra! h
  letI : IsEmpty b.index := h
  let f := regularRadial (fun _ => (1:ℝ)) continuous_const
  have hz := b.basis.hasSum_repr f |>.tsum_eq
  simp only [tsum_empty] at hz
  have hn := radial_norm f _ (regularRadial_coe _ _)
  simp [←hz] at hn

/-- Heat preparation at a fixed signed angular momentum. -/
theorem single_heat_preparation (J : AngularCharge) (b : ChargedBasis J) {β : ℝ} (hβ : 0 < β) :
    let μ := heatMidpoints β b.energy b.u
    let ρ := normalizedDuration (normalizeLaw μ)
    0 < μ univ ∧ μ univ < ⊤ ∧ IsProbabilityMeasure (normalizeLaw μ) ∧
    IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
    (∀ p : ℝ, 0 < p → (∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (L^(-p)) ∂ρ) < ⊤) ∧
    ∀ n : ℕ, (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂ρ) < ⊤ := by
  letI := basis_nonempty J b
  apply generic_heat_return (fun _ => J) _ _ b.g b.classicalMode
  intro p hp
  obtain ⟨K,_,hK⟩ := heat_mode_cost hβ hp
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (exp_pos _).le (zero_le_one.trans (radial_cost_identity (b.classicalMode i) hp).2))
    (fun i => hK _ _ _ _ (b.classicalMode i)) ((basis_square_trace J b).1.mul_left K)

/-- The normalization is taken once over all signed nonzero charges. -/
theorem all_charges_heat_preparation (b : (J : AngularCharge) → ChargedBasis J) {β : ℝ} (hβ : 0 < β) :
    let μ := heatMidpoints β (fun s : (Σ J : AngularCharge, (b J).index) => (b s.1).energy s.2)
      (fun s => (b s.1).u s.2)
    let ρ := normalizedDuration (normalizeLaw μ)
    0 < μ univ ∧ μ univ < ⊤ ∧ IsProbabilityMeasure (normalizeLaw μ) ∧
    IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
    (∀ p : ℝ, 0 < p → (∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (L^(-p)) ∂ρ) < ⊤) ∧
    ∀ n : ℕ, (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂ρ) < ⊤ := by
  let j : AngularCharge := ⟨1,by decide⟩
  letI : Nonempty (Σ J : AngularCharge, (b J).index) := ⟨⟨j, (basis_nonempty j (b j)).some⟩⟩
  exact generic_heat_return Sigma.fst _ _ (fun s => (b s.1).g s.2)
    (fun s => (b s.1).classicalMode s.2) (fun _ hp => full_radial_heat_cost b hβ hp)

end UV.ChargedBridge
