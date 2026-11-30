import UV.ThermalPairGraph
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Continuous carrier frequency and three-dimensional spatial momentum
in the zero-temperature bare pair-model lines. -/

noncomputable section
namespace UV.ThermalPair.Graph
open Real Set MeasureTheory UV.SectorPlane

abbrev ContinuumTransfer := ℝ × Spatial

/-- The spatially constant Maxwell mode is zero, including at zero
frequency. This is the same magnetic numerator used on the lattice. -/
def continuumMagnetic (r : ℝ) (p : ContinuumTransfer) : ℝ :=
  ‖p.2‖^2*exp (-(2*r)*‖p.2‖)/(p.1^2+‖p.2‖^2)

theorem continuumMagnetic_measurable (r : ℝ) : Measurable (continuumMagnetic r) := by
  unfold continuumMagnetic
  fun_prop

theorem continuumMagnetic_nonneg (r : ℝ) (p : ContinuumTransfer) : 0≤continuumMagnetic r p := by
  unfold continuumMagnetic
  positivity

theorem continuumMagnetic_le_one {r : ℝ} (hr : 0≤r) (p : ContinuumTransfer) :
    continuumMagnetic r p≤1 := by
  let k := ‖p.2‖
  have hk : 0≤k := norm_nonneg _
  have e : exp (-(2*r)*k)≤1 := exp_le_one_iff.mpr (by nlinarith)
  change k^2*exp (-(2*r)*k)/(p.1^2+k^2)≤1
  by_cases h : p.1^2+k^2=0
  · simp [h]
  · refine (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).2 ?_
    exact (mul_le_of_le_one_right (sq_nonneg k) e).trans (le_add_of_nonneg_left (sq_nonneg p.1))

private theorem spatial_exp_integrable {r : ℝ} (hr : 0<r) :
    Integrable (fun p : Spatial => exp (-r*‖p‖)) := by
  apply (integrable_fun_norm_addHaar (E := Spatial) volume (f := fun x => exp (-r*x))).2
  simpa only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul,rpow_two,rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (by norm_num) le_rfl hr

/-- Independently integrable frequency and spatial factors majorize each
continuum magnetic chord, even near the common soft point. -/
theorem continuumMagnetic_integrable {r : ℝ} (hr : 0<r) : Integrable (continuumMagnetic r) := by
  have poly (k : ℝ) (hk : 0≤k) : k^2 ≤ (2/r^2)*exp (r*k) := by
    have h := pow_div_factorial_le_exp (r*k) (mul_nonneg hr.le hk) 2
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith only [h]
  have hi := (integrable_inv_one_add_sq.mul_prod (spatial_exp_integrable hr)).const_mul (1+2/r^2)
  apply hi.mono' (continuumMagnetic_measurable r).aestronglyMeasurable
  filter_upwards with p
  let k := ‖p.2‖
  have hk : 0≤k := norm_nonneg _
  have factor : k^2/(p.1^2+k^2)≤(1+k^2)/(1+p.1^2) := by
    by_cases h : p.1^2+k^2=0
    · simp [h]; positivity
    · rw [div_le_div_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h)) (by positivity)]
      nlinarith only [sq_nonneg p.1, sq_nonneg (k^2)]
  have expbound : (1+k^2)*exp (-(2*r)*k)≤(1+2/r^2)*exp (-r*k) := by
    have h := add_le_add (one_le_exp_iff.mpr (mul_nonneg hr.le hk)) (poly k hk)
    apply (mul_le_mul_of_nonneg_right h (exp_pos (-(2*r)*k)).le).trans_eq
    rw [←one_add_mul, mul_assoc, ←exp_add]
    congr 2
    ring
  rw [Real.norm_of_nonneg (continuumMagnetic_nonneg r p)]
  change k^2*exp (-(2*r)*k)/(p.1^2+k^2)≤(1+2/r^2)*((1+p.1^2)⁻¹*exp (-r*k))
  calc _ = k^2/(p.1^2+k^2)*exp (-(2*r)*k) := by simp only [div_eq_mul_inv]; ring
       _ ≤ ((1+k^2)/(1+p.1^2))*exp (-(2*r)*k) := mul_le_mul_of_nonneg_right factor (exp_pos _).le
       _ = ((1+k^2)*exp (-(2*r)*k))*(1+p.1^2)⁻¹ := by simp only [div_eq_mul_inv]; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right expbound (by positivity : 0≤(1+p.1^2)⁻¹)).trans_eq (by ring)

/-- The exact single-chord zero-temperature frequency integral has the
physical measure dω/(2π) and includes the vanishing spatial zero mode. -/
theorem continuumMagnetic_frequency (r : ℝ) (p : Spatial) :
    (∫ ω : ℝ, continuumMagnetic r (ω,p))/(2*π) =
      (‖p‖/2)*exp (-(2*r)*‖p‖) := by
  let k := ‖p‖
  by_cases h : k=0
  · simp [continuumMagnetic, show ‖p‖=0 from h]
  have hk : 0<k := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  have eq (ω : ℝ) : continuumMagnetic r (ω,p) =
      (k^2*exp (-(2*r)*k))*(twoBandFrequencyBound k ω)^2 := by
    rw [twoBand_frequency_bound_sq]
    rfl
  simp_rw [eq]
  rw [integral_const_mul,(twoBand_frequency_integral hk).2]
  change k^2*exp (-(2*r)*k)*(π/k)/(2*π) = (k/2)*exp (-(2*r)*k)
  field_simp [pi_pos.ne', h]

def continuumHeat (u : ℝ) (p : Spatial) := exp (-u*‖p‖^2)

theorem continuumHeat_integrable {u : ℝ} (hu : 0<u) : Integrable (continuumHeat u) := by
  apply (integrable_fun_norm_addHaar (E := Spatial) volume (f := fun x => exp (-u*x^2))).2
  simpa only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul,rpow_two] using
    integrableOn_rpow_mul_exp_neg_mul_sq hu (s := 2) (by norm_num)

def continuumCharged (u m : ℝ) (p : ContinuumTransfer) : ℂ :=
  (continuumHeat u p.2:ℂ)*hoppingInterval (sqrt (m^2+‖p.2‖^2)) p.1

theorem continuumCharged_measurable (u m : ℝ) : Measurable (continuumCharged u m) := by
  unfold continuumCharged continuumHeat hoppingInterval
  fun_prop

theorem continuumCharged_bound {u m : ℝ} (hu : 0≤u) (hm : 0<m) (p : ContinuumTransfer) :
    ‖continuumCharged u m p‖≤continuumHeat u p.2*twoBandFrequencyBound m p.1 ∧
      continuumHeat u p.2≤1 ∧ twoBandFrequencyBound m p.1≤m⁻¹ := by
  let k := ‖p.2‖
  let E := sqrt (m^2+k^2)
  have mass : m^2≤E^2 := (le_add_of_nonneg_right (sq_nonneg k)).trans_eq (sq_sqrt (by positivity)).symm
  refine ⟨?_,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _)),
    (twoBand_resolvent_bound hm 0 _).2⟩
  rw [continuumCharged,norm_mul,hopping_interval_norm,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤continuumHeat u p.2 from (exp_pos _).le),abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply inv_anti₀ (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hm)))
  exact sqrt_le_sqrt (add_le_add_left mass _)

end UV.ThermalPair.Graph
