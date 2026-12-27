import UV.ZeroGibbsComparison
import UV.ZeroWaveTest

/-! Pair a single full determinant difference with a centered
score. The exponential in the physical wave number beats each
polynomial with a loss of inverse moments of the common depth. -/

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

set_option maxHeartbeats 1100000

def penalty (n : ℕ) := (n.factorial:ℝ) * 8^n

theorem attenuate_power (n : ℕ) (r : DepthPoint) {waveNum : ℝ} (hl : 0 ≤ waveNum) :
    waveNum^n * attenuation r waveNum ^ 2 ≤ penalty n * (r.val⁻¹)^n := by
  have hr := r.property.1
  have he : attenuation r waveNum ^ 2 = exp (-(r.val/8*waveNum)) := by
    rw [attenuation,sq,←exp_add]; congr 1; ring
  rw [he]
  apply (UV.pow_mul_exp_neg_le (by positivity : 0 < r.val/8) hl n).trans_eq
  unfold penalty
  rw [div_eq_mul_inv,←inv_pow,inv_div,div_eq_mul_inv,mul_pow,mul_assoc]

theorem score_gap {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ)
    {K : ℝ} (_hK : 0 ≤ K) (n : ℕ) :
    ∃ B A : ℝ, 0 ≤ B ∧ ∀ {waveNum : ℝ}, 1 ≤ waveNum → ∀ F : Standing D waveNum, ∀ g, Centered F K g →
      ∀ r X, X ∈ regularSet →
      |waveNum^n * (g X * (gibbs D κ m s e (r,X)-gibbs D κ m s e (r,remove (modes F) X)))| ≤
        A * (exp (B/r.val^2) * (r.val⁻¹)^n * size r X ^ 17) := by
  obtain ⟨A,B,hA,hB,h⟩ := gibbs_comparison D hκ hm s e
  refine ⟨B,penalty n * K * A,hB,?_⟩
  intro waveNum hl F g hg r X hx
  have hl₀ := zero_le_one.trans hl
  let w := attenuation r waveNum
  have hw : 0 ≤ w := (attenuation_range r hl₀).1.le
  have hh := h r waveNum hl₀ _ (modes_card F) (modes_shell F) X hx
  have hs := zero_le_one.trans (size_one r X)
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hl₀ n)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    (pow_nonneg hl₀ n)).trans
  calc
    _ = (waveNum^n * w^2) * (w^2 * |g X|) * (A * exp (B/r.val^2) * size r X ^ 15) := by
      unfold w
      ring
    _ ≤ (penalty n * (r.val⁻¹)^n) * (K * size r X ^ 2) *
          (A * exp (B/r.val^2) * size r X ^ 15) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (attenuate_power n r hl₀) (hg.bound _ _ hx) (by positivity)
          (by have := r.property.1; unfold penalty; positivity)) (by positivity)
    _ = _ := by ring

end UV.RelativeSoft.FlatPhoton