import UV.ZeroMeasuredResponse
import UV.RevisionSpectrumRigidity

/-! The full connected covariance and the spectral conclusion
at nonzero sampled frequencies. The spectral measure is not
assumed to have finite mass or a finite first or second moment. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)


variable (μ : Measure DepthPoint) [IsProbabilityMeasure μ] {κ m : ℝ}
  (hμ : RapidDepth μ) (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ) {a : ℝ} (ha : 0 ≤ a)

include hμ hκ hm ha

theorem rapid_measured (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ F : Standing D (sqrt (x+a)),
      |measured D μ κ m s e F - (x+a)⁻¹| ≤ C * x^(-N) := by
  obtain ⟨n,hn⟩ := exists_nat_gt N
  obtain ⟨C,hC,h⟩ := measured_high_frequency D μ hμ hκ hm s e ha n
  refine ⟨C,hC,?_⟩
  intro x hx F
  have hx₀ := zero_le_one.trans hx
  rw [Real.rpow_neg hx₀,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le hx) N),mul_comm]
  apply le_trans _ (h x hx F)
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hx hn.le).trans_eq
    (Real.rpow_natCast x n)) (abs_nonneg _)

variable (x : ℕ → ℝ) (hx : ∀ n, 0 < x n) (ht : Tendsto x atTop atTop)
  (F : ∀ n, Standing D (sqrt (x n+a)))

include ht in
theorem measured_third_moment :
    Tendsto (fun n => x n^3 * (measured D μ κ m s e (F n)-(x n+a)⁻¹)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := measured_high_frequency D μ hμ hκ hm s e ha 4
  have hu : Tendsto (fun n => C * (x n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  have hp := zero_lt_one.trans_le hn
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hp 3),←div_eq_mul_inv,le_div_iff₀ hp]
  exact le_trans (le_of_eq (by ring)) (h (x n) hn (F n))

include hx ht in
theorem measured_rigidity (hmono : Monotone x) (ρ : Measure ℝ)
    (hs : ∀ᵐ z ∂ρ, 0 ≤ z) (hi : ∀ n, Integrable (fun z => (x n+z)⁻¹) ρ)
    (rep : ∀ n, measured D μ κ m s e (F n) = ∫ z, (x n+z)⁻¹ ∂ρ) :
    ρ = Measure.dirac a ∧ ∀ n, measured D μ κ m s e (F n) = (x n+a)⁻¹ := by
  have he := measured_third_moment D μ hμ hκ hm s e ha x ht F
  simp_rw [rep] at he
  have hr := UV.RevisionSpectrum.sampled_photon_spectral_rigidity ρ a ha hs x hx hmono ht hi he
  refine ⟨hr,fun n => ?_⟩
  rw [rep,hr,integral_dirac]

end UV.RelativeSoft.FlatPhoton