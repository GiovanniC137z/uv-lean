import UV.RelativeChordFrame
import UV.ChordMaxwellBound
/-! The Gaussian labels stay on the integer grid. Both transverse projection
and harmonic damping use the physical reciprocal vectors of the flat cell. -/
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

open private polynomial_majorant frequency_ge_one from UV.HeatLinkMaxwellModes
open private chordMode chordMode_sum from UV.ChordMaxwellBound

def raw (k : MeanZeroMode) (u : UnitVector V) (X : Sample) :=
  compressedGaussianPhoton (slot k) (fun _ => 1) (D.mom k) u X

def read (r : ℝ) (u : UnitVector V) (X : Sample) (k : MeanZeroMode) :=
  exp (-r*‖D.mom k‖)*raw D k u (sample X)

theorem covariance (r : ℝ) (u v : UnitVector V) (k : MeanZeroMode) :
    (∫ X, read D r u X k*read D r v X k ∂commonGaussian 4) =
      exp (-2*r*‖D.mom k‖)*(WilsonPhotonPolarizations.mk u v).maxwell (fun _ => 1) (D.mom k) := by
  have hh : (∫ X,raw D k u X*raw D k v X ∂commonGaussian 4) =
      (WilsonPhotonPolarizations.mk u v).maxwell (fun _ => 1) (D.mom k) :=
    compressed_gaussian_photon_covariance (slot k) (fun _ _ h => congrArg (fun i : ModeSlot 4 => i.2.2) h) _ _ u v
  rw [←hh,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [regular_ae] with X hx
  have he : exp (-2*r*‖D.mom k‖)=exp (-r*‖D.mom k‖)*exp (-r*‖D.mom k‖) := by
    rw [←exp_add]; congr 1; ring
  simp only [read,sample,if_pos hx,he]
  ring

theorem raw_norm (k : MeanZeroMode) (u : UnitVector V) (X : Sample) :
    |raw D k u X| ≤ (√2*D.gap⁻¹) * ∑ a, |X (slot k a)| := by
  let L := (ℝ ∙ D.mom k)ᗮ
  have lower := (le_mul_of_one_le_right D.gap_pos.le (frequency_ge_one k)).trans (D.lower k)
  have comp (a : Fin 4) : |compressedMaxwellWeight (fun _ => 1) (D.mom k) u a| ≤ D.gap⁻¹ := by
    have hc : |(L.starProjection u.val) a|≤1 := (PiLp.norm_apply_le _ a).trans
      ((L.starProjection.le_opNorm _).trans (by rw [u.property,mul_one]; exact L.starProjection_norm_le))
    unfold compressedMaxwellWeight
    rw [abs_mul,norm_one,one_div,abs_of_nonneg (by positivity : 0 ≤ ‖D.mom k‖⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) hc).trans (inv_anti₀ D.gap_pos lower)
  unfold raw compressedGaussianPhoton
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (comp a) (sqrt_nonneg _)) (abs_nonneg _)

theorem compare {r K : ℝ} (hr : 0<r) (u : UnitVector V) (X : Sample)
    (k : MeanZeroMode) (n : ℕ)
    (hk : latticeFrequency k^n*exp (-(D.gap*r)*latticeFrequency k) ≤ K*rawRegularization k) :
    √2 * (latticeFrequency k^n * |read D r u X k|) ≤
      (K*2*D.gap⁻¹)*chordMode X k := by
  have hf : 0 ≤ latticeFrequency k := zero_le_one.trans (frequency_ge_one k)
  have h := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -r*‖D.mom k‖ ≤ -(D.gap*r)*latticeFrequency k by
      nlinarith [mul_le_mul_of_nonneg_left (D.lower k.val) hr.le])) (pow_nonneg hf n)).trans hk
  have hs := mul_le_mul h (raw_norm D k u (sample X)) (abs_nonneg _)
    ((by positivity : 0 ≤ latticeFrequency k^n*exp (-r*‖D.mom k‖)).trans h)
  rw [read,abs_mul,abs_of_pos (exp_pos _),←mul_assoc (latticeFrequency k^n)]
  apply (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)).trans_eq
  simp only [chordMode,rawWeight,slot,←Finset.mul_sum]
  linear_combination (K * rawRegularization k * D.gap⁻¹ *
    (∑ a : Fin 4, |sample X (k,0,a)|)) * (sq_sqrt (by norm_num : (0:ℝ)≤2))

theorem cost {r : ℝ} (hr : 0<r) (u : UnitVector V) (X : Sample) (n : ℕ) :
    Summable (fun k => √2 * (latticeFrequency k.val^n * |read D r u X k|)) := by
  refine ((chordMode_sum X).1.mul_left ((8*((n+6).factorial/(D.gap*r)^(n+6)))*2*D.gap⁻¹)).of_nonneg_of_le
    (fun k => mul_nonneg (sqrt_nonneg _) (mul_nonneg (pow_nonneg (sqrt_nonneg _) n) (abs_nonneg _))) ?_
  exact fun k => compare D hr u X k n (polynomial_majorant (mul_pos D.gap_pos hr) n k)

end UV.RelativeSoft.FlatPhoton
