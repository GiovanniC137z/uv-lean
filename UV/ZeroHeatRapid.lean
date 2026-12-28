import UV.ZeroHeatFrequency

/-! The estimate in squared carrier frequency, including a
little-o third-moment bound on the discrete samples. -/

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

set_option maxHeartbeats 1200000

open UV.ContinueCurvatureGaussian UV.MaxwellTranslation UV.ResumeCurvatureRawIdentity

variable {r a m : ℝ} (hr : 0 < r) (ha : 0 < a) (hm : 0 < m) (s e : ℝ)

include hm
theorem heat_high_frequency {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ F : Standing D (sqrt (x+b)),
      x^n * |heatMeasured F hr ha s e m - (x+b)⁻¹| ≤ C := by
  obtain ⟨C,hC,h⟩ := heat_power D hr ha hm s e (2*n)
  refine ⟨C,hC,?_⟩
  intro x hx F
  have hl := hx.trans (le_add_of_nonneg_right hb)
  have hm' := h (one_le_sqrt.mpr hl) F
  rw [pow_mul,sq_sqrt (zero_le_one.trans hl)] at hm'
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hx)
    (le_add_of_nonneg_right hb) n) (abs_nonneg _)).trans hm'

variable {b : ℝ} (hb : 0 ≤ b)
include hb

theorem rapid_heat (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ F : Standing D (sqrt (x+b)),
      |heatMeasured F hr ha s e m - (x+b)⁻¹| ≤ C * x^(-N) := by
  obtain ⟨n,hn⟩ := exists_nat_gt N
  obtain ⟨C,hC,h⟩ := heat_high_frequency D hr ha hm s e hb n
  refine ⟨C,hC,?_⟩
  intro x hx F
  have hx₀ := zero_le_one.trans hx
  rw [Real.rpow_neg hx₀,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le hx) N),mul_comm]
  apply le_trans _ (h x hx F)
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hx hn.le).trans_eq
    (Real.rpow_natCast x n)) (abs_nonneg _)

variable (x : ℕ → ℝ) (hx : ∀ n, 0 < x n) (ht : Tendsto x atTop atTop)
  (F : ∀ n, Standing D (sqrt (x n+b)))

include ht in
theorem heat_third_moment :
    Tendsto (fun n => x n^3 * (heatMeasured (F n) hr ha s e m-(x n+b)⁻¹)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := heat_high_frequency D hr ha hm s e hb 4
  have hu : Tendsto (fun n => C * (x n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  have hp := zero_lt_one.trans_le hn
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hp 3),←div_eq_mul_inv,le_div_iff₀ hp]
  exact le_trans (le_of_eq (by ring)) (h (x n) hn (F n))

end UV.RelativeSoft.FlatPhoton