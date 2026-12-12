import UV.NextDispersionExcursion

/-! Matching the odd-character excursion law to a prescribed gapped spectral
measure and relating the mass shift to the first moment. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV.DispersionNodes

def oddRate (k : ℝ) (ρ : Measure ℝ) :=
  ρ.withDensity (fun s => ENNReal.ofReal (s/(4*k)))

def addedBand (k : ℝ) (ν : Measure ℝ) :=
  ν.withDensity (fun s => ENNReal.ofReal (4*k/s))

theorem odd_band_matching {k : ℝ} (hk : 0 < k) {ρ ν : Measure ℝ}
    (hr : ∀ᵐ s ∂ρ, 0 < s) (hn : ∀ᵐ s ∂ν, 0 < s) :
    addedBand k ν = ρ ↔ ν = oddRate k ρ := by
  constructor
  · intro h
    rw [← h]
    unfold oddRate addedBand
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    exact (withDensity_congr_ae (μ:=ν) (g:=1) (by
      filter_upwards [hn] with s hs
      rw [Pi.mul_apply,← ENNReal.ofReal_mul (by positivity)]
      simp [show 4*k/s*(s/(4*k)) = 1 by field_simp])).trans withDensity_one |>.symm
  · intro h
    rw [h]
    unfold oddRate addedBand
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    refine (withDensity_congr_ae (g:=1) ?_).trans withDensity_one
    filter_upwards [hr] with s hs
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (by positivity)]
    simp [show s/(4*k)*(4*k/s) = 1 by field_simp]

/-- Integrated scalar response, including the actual chord and gamma integral.
Only the added band is counted. -/
theorem odd_excursion_scalar {k X : ℝ} (hk : 0 < k) (hx : 0 < X)
    {ρ : Measure ℝ} (hr : ∀ᵐ s ∂ρ, 0 < s) :
    (∫ s, k/X * (2*√(s/4)/√π *
      (UV.LateFinish.raised (3/2) s 0 - UV.LateFinish.raised (3/2) s X))
        ∂oddRate k ρ) = ∫ s, (X+s)⁻¹ ∂ρ := by
  unfold oddRate
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hr] with s hs
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    UV.LateFinish.excursion_response hs hx.le]
  field_simp

/-- The total rate is finite and gives the exact nonlinear mass equation. -/
theorem odd_mass_equation {k : ℝ} (hk : 0 < k) {ρ : Measure ℝ}
    (hr : ∀ᵐ s ∂ρ, 0 < s) (hi : Integrable (fun s : ℝ => s) ρ) (m μ : ℝ) :
    (oddRate k ρ) univ < ⊤ ∧
    (μ = m + 2 * (oddRate k ρ).real univ ↔ (∫ s, s ∂ρ) = 2*(μ-m)*k) := by
  have he : (oddRate k ρ) univ = ENNReal.ofReal ((∫ s, s ∂ρ) / (4*k)) := by
    unfold oddRate
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← integral_div,
      ofReal_integral_eq_lintegral_ofReal (hi.div_const (4*k))
        (hr.mono fun s h => div_nonneg h.le (by positivity))]
  have hnn := integral_nonneg_of_ae (hr.mono fun _ h => h.le)
  rw [Measure.real,he, ENNReal.toReal_ofReal (div_nonneg hnn (by positivity))]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  field_simp
  constructor <;> intro h <;> linarith

/-- The bare return trace h is independent of the streaming mass. -/
def oddMoment (h : ℝ → ℝ) (m μ : ℝ) :=
  2*(μ-m) * ∫ t in Ioi (0:ℝ), exp (-μ*t) * h t

theorem oddMoment_integral (h : ℝ → ℝ) (m μ : ℝ) :
    oddMoment h m μ =
      ∫ t in Ioi (0:ℝ), 2*((μ-m)*t * exp (-((μ-m)*t))) * (exp (-m*t)*h t/t) := by
  unfold oddMoment
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp
  rw [show -μ*t = -((μ-m)*t) + -m*t by ring, exp_add]
  field_simp

theorem oddMoment_analytic {h : ℝ → ℝ} {m : ℝ} (hn : ∀ t : ℝ, 0 < t → 0 ≤ h t)
    (hi : IntegrableOn (fun t => exp (-m*t)*h t/t) (Ioi (0:ℝ))) :
    (∀ μ ≥ m, oddMoment h m μ ≤
      2/exp 1 * ∫ t in Ioi (0:ℝ), exp (-m*t)*h t/t) ∧
    ContinuousOn (oddMoment h m) (Ici m) ∧
    Tendsto (oddMoment h m) atTop (𝓝 0) := by
  let v := fun t => exp (-m*t)*h t/t
  let g := fun μ t => 2*((μ-m)*t * exp (-((μ-m)*t))) * v t
  have he : oddMoment h m = fun μ => ∫ t in Ioi (0:ℝ), g μ t := funext (oddMoment_integral h m)
  have hg (μ) : AEStronglyMeasurable (g μ) (volume.restrict (Ioi (0:ℝ))) :=
    (show Measurable (fun t => 2*((μ-m)*t * exp (-((μ-m)*t)))) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  have hv := hi.const_mul (2/exp 1)
  have hb (μ) (hμ : m ≤ μ) :
      ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖g μ t‖ ≤ 2/exp 1 * v t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hv' : 0 ≤ v t := div_nonneg (mul_nonneg (exp_pos _).le (hn t ht')) ht'.le
    let z := (μ-m)*t
    have hz : 0 ≤ z := mul_nonneg (sub_nonneg.mpr hμ) ht'.le
    change ‖2*(z * exp (-z))*v t‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ hv'
    rw [exp_neg,le_div_iff₀ (exp_pos 1)]
    have h1 := Real.add_one_le_exp (z-1)
    rw [exp_sub,le_div_iff₀ (exp_pos 1)] at h1
    field_simp
    linarith
  rw [he]
  refine ⟨?_,?_,?_⟩
  · intro μ hμ
    rw [← integral_const_mul]
    exact integral_mono_ae (hv.mono' (hg μ) (hb μ hμ)) hv
      ((hb μ hμ).mono fun _ h₀ => (Real.le_norm_self _).trans h₀)
  · apply continuousOn_of_dominated (fun μ _ => hg μ) hb hv
    exact .of_forall fun t => by unfold g; fun_prop
  · conv_rhs => rw [← integral_zero (μ:=volume.restrict (Ioi (0:ℝ))) (G:=ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (F:=g) (f:=fun _ => (0:ℝ)) (fun t => 2/exp 1 * v t)
      (.of_forall hg) ((eventually_ge_atTop m).mono hb) hv
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hl : Tendsto (fun μ => (μ-m)*t) atTop atTop :=
      by simpa only [id_eq,sub_eq_add_neg] using
        (tendsto_atTop_add_const_right _ (-m) tendsto_id).atTop_mul_const ht'
    have hlim := (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hl).const_mul 2).mul_const (v t)
    simpa only [g,Function.comp_def,pow_one,mul_zero,zero_mul] using hlim

end UV.DispersionNodes
