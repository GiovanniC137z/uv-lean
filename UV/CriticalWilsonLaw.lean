import UV.CriticalWilsonSlots
import UV.AdvanceCurvatureLines

/-! Gaussian readouts and all integral moments, including zero variance, on the same common sample space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical

def Normal (C:ℝ) (Y:Sample→ℝ):Prop :=
  ∃ v:ℝ≥0, (v:ℝ)≤8*C ∧ MeasurePreserving Y (commonGaussian 4) (gaussianReal 0 v)

theorem read_law (u:UnitVector V) (B:MeanZeroMode→ℝ) {Y:Sample→ℝ}
    (h:∀ X,HasSum (fun k=>FlatPhoton.read D r u X k*B k) (Y X))
    {C:ℝ} (H:∀ F:Finset MeanZeroMode,∑ k∈F,heatVariance D r k * B k ^2 ≤ C):
    Normal C Y:=by
  have m:Measurable Y:=by
    apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset MeanZeroMode))
      (f:=fun F X=>∑ k∈F,FlatPhoton.read D r u X k*B k)
    · intro F
      apply Finset.measurable_sum
      intro k _
      unfold FlatPhoton.read raw compressedGaussianPhoton
      exact (measurable_const.mul (Finset.measurable_sum _ fun a _ =>
        measurable_const.mul (sample_meas (slot k a)))).mul_const _
    exact tendsto_pi_nhds.mpr h
  have s:=summable_of_sum_le (f:=fun i=>(weights D r u B i)^2) (fun _=>sq_nonneg _) (weights_sum D u B H)
  have l:=le_of_tendsto s.hasSum (.of_forall (weights_sum D u B H))
  refine ⟨⟨(∑' i,(weights D r u B i)^2)/2,div_nonneg (tsum_nonneg fun _ => sq_nonneg _) zero_le_two⟩,
    ?_,m,gaussian_of_aemeasurable_cutoff_limit readoutSlots readoutSlots_cofinal _ _ m s ?_⟩
  · change (∑' i,(weights D r u B i)^2)/2≤_
    linarith only [l]
  filter_upwards [regular_ae] with X hx
  have l₀: Tendsto (fun R:ℝ=>∑ k∈retainedModes R,FlatPhoton.read D r u X k*B k) atTop (𝓝 (Y X)):=
    (h X).comp UV.AdvanceCurvatureLines.retainedModes_tendsto
  apply l₀.congr'
  filter_upwards with R
  change _ = finiteLinear (retainedModes R ×ˢ Finset.univ) (weights D r u B) X
  rw [weights_finite]
  simp only [FlatPhoton.read,sample,if_pos hx]

def moment (C:ℝ) (n:ℕ):= (√(8*C))^n * (∫ x:ℝ, |x|^n ∂gaussianReal 0 1)

theorem moment_nonneg (C:ℝ) (n:ℕ):0≤moment C n:=
  mul_nonneg (by positivity) (integral_nonneg fun _=>by positivity)

variable {C:ℝ} {Y:Sample→ℝ}
theorem Normal.meas (h:Normal C Y): Measurable Y:=h.choose_spec.2.measurable

theorem Normal.integrable (h:Normal C Y) (n:ℕ):
    Integrable (fun X=>|Y X|^n) (commonGaussian 4):=
  memLp_one_iff_integrable.mp (gaussian_interval_moments h.choose_spec.2 (by simp) n)

theorem Normal.bound (h:Normal C Y) (n:ℕ):
    (∫ X,|Y X|^n ∂commonGaussian 4) ≤ moment C n:=by
  obtain ⟨v,hv,p⟩:=h
  have w:=gaussian_absolute_moment p n
  simp only [rpow_natCast] at w
  rw [w]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hv) _)
    (integral_nonneg fun _=>by positivity)


end UV.CriticalWilson
