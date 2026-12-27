import UV.ZeroLineMoment

/-! A positive matrix law induces a positive scalar law in every
unit spinor. It suffices to rule out the spectral law for a single
fixed spinor with carrier Clifford eigenvalue +1. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.ContinueRelativeSpectralMoment

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (P : Measure Ω) [IsProbabilityMeasure P] {m : ℝ} (hm : 0 < m)
  {R : H →L[ℂ] H} (hR : MassIdentity m R)
  {Y : Ω → H →L[ℂ] H} (hs : ∀ y, skewReal (Y y)) (h : StronglyMeasurable Y)
  (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (ht : Tendsto w atTop atTop)
  (f : ℕ → H) (hf : ∀ n, ‖f n‖ = 1)
  (he : ∀ n, R (f n) = UV.ContinueRelativeSpectralMoment.kernel (w n) m • f n)
  {B : Ω → ℝ} (hb : Integrable B P) (hg : ∀ n y, w n ^ 4 * ‖Y y (R (f n))‖ ≤ B y)

omit [CompleteSpace H] in
theorem eigen_diagonal (R : H →L[ℂ] H) (f : H) (hf : ‖f‖ = 1) (c : ℂ)
    (he : R f = c • f) : ⟪f,R f⟫ = c := by
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hf]
  norm_num

include hm hR hs h hw ht hf he hb hg

theorem line_asymptotic :
    Tendsto (fun n => (((w n)^3 : ℝ) : ℂ) *
      (diagonal P R Y (f n) - UV.ContinueRelativeSpectralMoment.kernel (w n) m)) atTop (𝓝 0) := by
  let C := (∫ y, B y ∂P) / m
  have hu : Tendsto (fun n => C * (w n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_pos (hw n) 3).le,
    ←div_eq_mul_inv,le_div_iff₀ (hw n),←eigen_diagonal R _ (hf n) _ (he n)]
  exact le_trans (le_of_eq (by ring)) (diagonal_error P hm hR hs h _ (hf n)
    _ (pow_pos (hw n) 4).le hb (hg n))

theorem no_positive_line (inj : Function.Injective R)
    (k : ℕ) (hn : ¬ ∀ᵐ y ∂P, Y y (R (f k)) = 0) :
    ¬ ∃ ρ : Measure ℝ, (∀ n, Integrable (UV.ContinueRelativeSpectralMoment.kernel (w n)) ρ) ∧
      ∀ n, diagonal P R Y (f n) = UV.ContinueRelativeSpectralMoment.coefficient ρ (w n) := by
  rintro ⟨ρ,hi,rep⟩
  have ha := line_asymptotic P hm hR hs h w hw ht f hf he hb hg
  simp_rw [rep] at ha
  have hr := measure_eq_dirac_of_resolvent_error hw ht hi ha
  apply diagonal_strict P hm hR hs h inj _ (he k) hn
  rw [rep,hr,UV.ContinueRelativeSpectralMoment.coefficient,integral_dirac,eigen_diagonal R _ (hf k) _ (he k)]

end UV.RelativeSpectrum