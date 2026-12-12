import UV.WindingDiracGaussian
import UV.ContinueChargedWindingMagnetic
import UV.RawDiracMagneticTrace

/-! Charged winding Fourier phase, arbitrary real proper-time weight,
and the bare magnetic coefficient of the same four-component source. -/
noncomputable section

open MeasureTheory Real Set Filter UV.ExtendNativeHolonomy
open scoped ENNReal Topology
namespace UV.ChargedWord

variable {E : Type} [NormedAddCommGroup E] (C : NormalCircle E)

/-- Proper-time factors before multiplying the Gaussian loop and the tests.
The power includes the ordered-time Jacobian, the circle prefactor and dt/t.
The overall constant is restored in [proper_normalization]. -/
def proper (r : ℕ) (w : ℤ) (t θ : ℝ) : ℂ :=
  ((t ^ ((r:ℝ)-3/2) * exp (-(C.mass^2*t)) : ℝ) : ℂ) * windingNormalHeatTerm C t θ w

theorem proper_normalization (r : ℕ) (w : ℤ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ((C.length / (2 * √(4*π)) : ℝ) : ℂ) * proper C r w t θ =
      ((t^r * exp (-(C.mass^2*t)) / (2*t) * (C.length / √(4*π*t)) : ℝ) : ℂ) *
        windingNormalHeatTerm C t θ w := by
  rw [proper, ← mul_assoc, ← Complex.ofReal_mul, sqrt_mul (show (0:ℝ) ≤ 4*π by positivity) t,
    show (r:ℝ)-3/2 = r-1-(1/2:ℝ) by ring, rpow_sub ht, rpow_sub ht,
    rpow_natCast, rpow_one, ← sqrt_eq_rpow]
  congr 2
  field_simp

set_option maxHeartbeats 800000 in
theorem phase_derivative (w : ℤ) (t : ℝ) (z : ℂ) (d : ℕ) :
    iteratedDeriv d (fun θ => z * windingNormalHeatTerm C t θ w) =
      fun θ => ((w:ℂ) * Complex.I)^d * (z * windingNormalHeatTerm C t θ w) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ, ih]
    funext θ
    have h : HasDerivAt (fun x => windingNormalHeatTerm C t x w)
        (windingNormalHeatTerm C t θ w * ((w:ℂ) * Complex.I)) θ := by
      unfold windingNormalHeatTerm
      simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_one, mul_one] using (((((hasDerivAt_id' θ).const_mul (w:ℝ)).ofReal_comp.mul_const
        Complex.I).const_add ((↑(-(w:ℝ)^2*C.length^2/(4*t) : ℝ) : ℂ))).cexp)
    rw [((h.const_mul z).const_mul (((w:ℂ) * Complex.I)^d)).deriv, pow_succ]
    ring

def size (r d : ℕ) (w : ℤ) (t θ : ℝ) : ℝ≥0∞ :=
  ‖((w:ℂ)*Complex.I)^d * proper C r w t θ‖ₑ

def nonzeroCost (F : ℤ → ℝ → ℝ≥0∞) :=
  ∑' w, ∫⁻ t in Ioi (0:ℝ), if w = 0 then 0 else F w t

theorem proper_cost (r d : ℕ) (θ q : ℝ) :
    nonzeroCost (fun w t => size C r d w t θ * ENNReal.ofReal (t^q)) < ⊤ := by
  have hm := C.mass_pos
  have hL := C.length_pos
  apply lt_of_le_of_lt _ (nonzero_winding_proper_time
    (b := C.mass ^ 2) (a := C.length ^ 2 / 4) (by positivity) (by positivity)
    ((r:ℝ)-3/2+q) d)
  apply ENNReal.tsum_le_tsum
  intro w
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  by_cases hw : w = 0
  · simp [hw]
  rw [if_neg hw, if_neg hw, size, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [proper, windingNormalHeatTerm, norm_mul, norm_pow, Complex.norm_I, mul_one,
    Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity :
      0 ≤ t ^ ((r:ℝ)-3/2) * exp (-(C.mass^2*t))), rpow_add ht]
  rw [show ‖(w:ℂ)‖ = |(w:ℝ)| by norm_cast,
    show -(C.mass^2*t)-C.length^2/4*(w:ℝ)^2/t =
      -(C.mass^2*t)+ -(w:ℝ)^2*C.length^2/(4*t) by ring, exp_add]
  exact le_of_eq (by ring)

open UV.RawDirac UV.RootMagnetic UV.RootMagneticLandauTransform UV.RootMagneticHeatRows
open UV.RootMagneticLocalTrace UV.RootMagneticSpatialGraph

/-- Extract B² from the local four-spin trace before integrating in time. -/
theorem magnetic_limit (θ : ℝ) {t : ℝ} (ht : 0 < t) (S : Set (ℝ × Transverse))
    (hS : MeasurableSet S) (hf : spatialMeasure S ≠ ∞) (hv : spatialMeasure.real S ≠ 0) :
    Tendsto (fun B => normalHeatTrace C t θ * relativeHeat B C.mass t S hS / (2*t) / B^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (chargedMagneticProperDensity C θ t)) := by
  have ha : Tendsto (fun B : ℝ => B*t) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)
        (a := 0))).mul_const t)
    · filter_upwards [self_mem_nhdsWithin] with B hB using mul_ne_zero hB ht.ne'
  have h := (bracket_quadratic.comp ha).const_mul (3 * chargedMagneticProperDensity C θ t)
  rw [show 3 * chargedMagneticProperDensity C θ t * (1 / 3) =
    chargedMagneticProperDensity C θ t by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  change B ≠ 0 at hB
  rw [relativeHeat_value _ _ ht S hS hf hv, Function.comp_apply, chargedMagneticProperDensity,
    show -t*C.mass^2 = -(C.mass^2*t) by ring]
  field_simp
  ring

end UV.ChargedWord
