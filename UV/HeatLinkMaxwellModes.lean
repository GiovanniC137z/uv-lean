import UV.ContinueCompressedModesMaxwell
import UV.ContinueCurvatureModes
import UV.ContinueOSResolvent
import UV.HeatLinkChargedMarks
import UV.Convergence

/-! One real Maxwell Gaussian product on the locked period-2π chart.
The same probability-one set controls every positive harmonic readout
depth and every spatial derivative order. The test polarization is a unit vector. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.ResumeCurvatureRawBounds
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped ENNReal Classical
namespace UV.HeatLinkMaxwell

abbrev Sample := ModeSlot 4 → ℝ

def rawWeight (X : Sample) (i : ModeSlot 4) := rawRegularization i.1*|X i|

def regularSet : Set Sample := {X | (∑' i, ENNReal.ofReal (rawWeight X i))<∞}

theorem regular_meas : MeasurableSet regularSet :=
  measurableSet_lt (Measurable.ennreal_tsum (fun i => (measurable_const.mul (measurable_pi_apply i).abs).ennreal_ofReal)) measurable_const

theorem regular_ae : ∀ᵐ X ∂commonGaussian 4, X∈regularSet :=
  (ae_rawCommon_summable 4).mono fun _ h => h.tsum_ofReal_ne_top.lt_top

def sample (X : Sample) : Sample := if X∈regularSet then X else 0

theorem sample_meas (i : ModeSlot 4) : Measurable (fun X => sample X i) := by
  change Measurable (fun X : Sample => (if X∈regularSet then X else 0) i)
  simp_rw [ite_apply]; exact Measurable.ite regular_meas (measurable_pi_apply i) measurable_const

theorem sample_summable (X : Sample) : Summable (rawWeight (sample X)) := by
  by_cases h : X∈regularSet
  · have h' := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (rawWeight X i)) (ne_of_lt h)
    simpa only [sample,if_pos h,rawWeight,ENNReal.toReal_ofReal (mul_nonneg (rawRegularization_nonneg _) (abs_nonneg _))] using h'
  · rw [sample,if_neg h]
    change Summable (fun i : ModeSlot 4 => rawRegularization i.1*|(0:Sample) i|)
    simp
    exact summable_zero

def slot (k : MeanZeroMode) (a : Fin 4) : ModeSlot 4 := (k,(0,a))

def rawCoefficient (k : MeanZeroMode) (u : UnitVector OSFourSpace) (X : Sample) :=
  compressedGaussianPhoton (slot k) (fun _ => 1) (phaseVector k) u X

theorem raw_covariance (k : MeanZeroMode) (u v : UnitVector OSFourSpace) :
    (∫ X, rawCoefficient k u X*rawCoefficient k v X ∂commonGaussian 4) =
      (WilsonPhotonPolarizations.mk u v).maxwell (fun _ => 1) (phaseVector k) :=
  compressed_gaussian_photon_covariance (slot k) (fun _ _ h => congrArg (fun i : ModeSlot 4 => i.2.2) h) _ _ u v

theorem frequency_norm (k : MeanZeroMode) : ‖phaseVector k‖=latticeFrequency k := by
  simpa only [phaseLinear,innerSL_apply_norm] using phaseLinear_norm k

private theorem frequency_ge_one (k : MeanZeroMode) : 1≤latticeFrequency k :=
  (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (latticeHeight_ne_zero k.2))).trans (latticeHeight_le_latticeFrequency k)

private theorem component_weight (k : MeanZeroMode) (u : UnitVector OSFourSpace) (a : Fin 4) :
    |compressedMaxwellWeight (fun _ => 1) (phaseVector k) u a|≤1 := by
  let L := (ℝ ∙ phaseVector k)ᗮ
  have hc : |(L.starProjection u.val) a|≤1 := (PiLp.norm_apply_le _ a).trans
    ((L.starProjection.le_opNorm _).trans (by rw [u.property,mul_one]; exact L.starProjection_norm_le))
  unfold compressedMaxwellWeight
  rw [abs_mul,norm_one,frequency_norm,abs_of_nonneg (div_nonneg zero_le_one (sqrt_nonneg _) : 0≤1/latticeFrequency k)]
  exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (frequency_ge_one k) (sqrt_nonneg _)) (abs_nonneg _)).trans (by rw [one_mul]; exact hc)

theorem raw_bound (k : MeanZeroMode) (u : UnitVector OSFourSpace) (X : Sample) :
    |rawCoefficient k u X| ≤ sqrt 2 * ∑ a, |X (slot k a)| := by
  change |∑ a, (sqrt 2*compressedMaxwellWeight (fun _ => 1) (phaseVector k) u a)*X (slot k a)|≤_
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro a _
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sqrt_nonneg _) (component_weight k u a)) (abs_nonneg _)

private theorem polynomial_majorant {r : ℝ} (hr : 0<r) (n : ℕ) (k : MeanZeroMode) :
    (latticeFrequency k)^n * exp (-r*latticeFrequency k) ≤
      (8*((n+6).factorial/r^(n+6)))*rawRegularization k := by
  let x := latticeFrequency k
  have hx : 1≤x := frequency_ge_one k
  have hx' : 0≤x := zero_le_one.trans hx
  have h₁ : (1+x^2)^3≤8*x^6 := by
    calc
      _ ≤ (2*x^2)^3 := pow_le_pow_left₀ (by positivity) (by nlinarith [one_le_pow₀ hx (n := 2)]) _
      _ = _ := by ring
  change x^n*exp (-r*x) ≤ (8*((n+6).factorial/r^(n+6)))*((1+x^2)^3)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (x^n*exp (-r*x))*(8*x^6) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 8*(x^(n+6)*exp (-r*x)) := by rw [pow_add]; ring
    _ ≤ _ := by rw [neg_mul]; exact mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le hr hx' (n+6)) (by norm_num)

def readCoefficient (r : ℝ) (k : MeanZeroMode) (u : UnitVector OSFourSpace) (X : Sample) :=
  exp (-r*latticeFrequency k)*rawCoefficient k u (sample X)

theorem coefficient_summable {r : ℝ} (hr : 0<r) (n : ℕ) (u : UnitVector OSFourSpace) (X : Sample) :
    Summable (fun k : MeanZeroMode => latticeFrequency k^n*|readCoefficient r k u X|) := by
  let M : ℝ := 8*((n+6).factorial/r^(n+6))
  have hs (a : Fin 4) : Summable (fun k => rawRegularization k*|sample X (slot k a)|) := by
    change Summable ((rawWeight (sample X)) ∘ fun k : MeanZeroMode => slot k a)
    exact (sample_summable X).comp_injective (i := fun k : MeanZeroMode => slot k a) (fun _ _ h => congrArg (fun i : ModeSlot 4 => i.1) h)
  have hb : Summable (fun k : MeanZeroMode => (M*sqrt 2)*∑ a, rawRegularization k*|sample X (slot k a)|) :=
    (summable_sum (s := Finset.univ) (fun a _ => hs a)).mul_left _
  apply hb.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (sqrt_nonneg _) _) (abs_nonneg _))
  intro k
  rw [readCoefficient,abs_mul,abs_of_pos (exp_pos _),←mul_assoc]
  have h := mul_le_mul (polynomial_majorant hr n k) (raw_bound k u (sample X)) (abs_nonneg _) (by dsimp [M,rawRegularization]; positivity)
  apply h.trans_eq
  dsimp only [M]
  rw [←Finset.mul_sum]; ring

end UV.HeatLinkMaxwell
