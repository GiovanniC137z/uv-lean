import UV.MeasuredFinishDuration

/-! Spectral integrals for the rank-one inverse construction and
the subtracted two-mark mass weight on a transverse readout. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real
variable {μ : Measure ℝ} {X g : ℝ}
def massR (μ : Measure ℝ) (X : ℝ) := ∫ s, (X+s)⁻¹ ∂μ
def massZ (μ : Measure ℝ) (g : ℝ) := 1-g^2*(∫ s, s⁻¹ ∂μ)
def observedPhoton (μ : Measure ℝ) (g X : ℝ) :=
  massZ μ g/X + g^2*(∫ s, (s*(X+s))⁻¹ ∂μ)

theorem inverse_spectrum (hμ : ∀ᵐ s ∂μ, 0<s) (hi : Integrable Inv.inv μ)
    (hX : 0<X) (g : ℝ) :
    Integrable (fun s => (X+s)⁻¹) μ ∧ Integrable (fun s => (s*(X+s))⁻¹) μ ∧
      observedPhoton μ g X = (1-g^2*massR μ X)/X := by
  have hr : Integrable (fun s => (X+s)⁻¹) μ := by
    apply hi.mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [hμ] with s hs
    rw [norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_anti₀ hs (le_add_of_nonneg_left hX.le)
  have hh : (fun s => (s*(X+s))⁻¹) =ᵐ[μ] fun s => (s⁻¹-(X+s)⁻¹)/X := by
    filter_upwards [hμ] with s hs
    field_simp; ring
  refine ⟨hr,((hi.sub hr).div_const X).congr hh.symm,?_⟩
  rw [observedPhoton,massZ,massR,integral_congr_ae hh,integral_div,integral_sub hi hr]
  ring

theorem inverse_spectrum_density {ρ : ℝ→ℝ} {t₀ : ℝ} (ht : 0<t₀)
    (hm : Measurable ρ) (hρ : ∀ s ∈ Ioi t₀, 0≤ρ s)
    (hi : IntegrableOn (fun s => ρ s/s) (Ioi t₀)) (hX : 0<X) (g : ℝ) :
    let R := ∫ s in Ioi t₀, ρ s/(X+s)
    let Z := 1-g^2 * ∫ s in Ioi t₀, ρ s/s
    IntegrableOn (fun s => ρ s/(X+s)) (Ioi t₀) ∧
      IntegrableOn (fun s => ρ s/(s*(X+s))) (Ioi t₀) ∧
      (1-g^2*R)/X = Z/X + g^2*(∫ s in Ioi t₀, ρ s/(s*(X+s))) := by
  intro R Z
  have hr : IntegrableOn (fun s => ρ s/(X+s)) (Ioi t₀) := by
    apply hi.mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp := ht.trans hs
    have h := hρ s hs
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left h hp (le_add_of_nonneg_left hX.le)
  have hh : (fun s => ρ s/(s*(X+s))) =ᵐ[volume.restrict (Ioi t₀)]
      fun s => (ρ s/s-ρ s/(X+s))/X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp := ht.trans hs
    field_simp; ring
  refine ⟨hr,((hi.sub hr).div_const X).congr hh.symm,?_⟩
  unfold Z R
  rw [integral_congr_ae hh,integral_div,integral_sub hi hr]
  ring

theorem mass_bracket [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0<s) (hX : 0≤X)
    {c p : ℝ} (hp : 0≤p) (hc : p≤c) :
    let M := μ.real univ
    let G := ∫ s, s/(X+s) ∂μ
    c*X*massR μ X ≤ M*c - p*G ∧ M*c-p*G ≤ M*c ∧
      (X=0 → p=c → M*c-p*G=0) := by
  intro M G
  have hg : Integrable (fun s => s/(X+s)) μ := by
    apply (integrable_const 1).mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [hμ] with s hs
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hX)
  have e : M-G = X*massR μ X := by
    have h1 : M = ∫ _ : ℝ, (1:ℝ) ∂μ := by simp [M]
    unfold G massR
    rw [h1,←integral_sub (integrable_const _) hg,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hμ] with s hs
    field_simp; ring
  have hpos : 0≤G := by
    apply integral_nonneg_of_ae
    filter_upwards [hμ] with s hs
    positivity
  rw [mul_assoc,←e]
  refine ⟨by nlinarith,sub_le_self _ (mul_nonneg hp hpos),?_⟩
  rintro rfl rfl
  rw [zero_mul,sub_eq_zero] at e
  rw [e,mul_comm,sub_self]

end UV.MeasuredFinish
