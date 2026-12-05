import UV.PositiveBoundaryRetarded

/-! Retarded boundary values from the quadratic displacement of the oriented
GT frequency. The continuum noise has the same density on both frequency
sheets. -/
noncomputable section
open MeasureTheory Filter Set Complex UV.Carrier UV.SectorPlane
open scoped Topology
namespace UV.RevisionSpectrum

def shiftedGTFrequency (p h : ℝ) : ℂ := (p : ℂ) + (h : ℂ) * I

/-- Literal directed displacement on a locked plane before squaring. -/
theorem shifted_frequency_in_plane {E : Type*} [NormedAddCommGroup E] (d : Plane E)
    (p : ℝ) (h : Height) :
    directed (shiftedGTFrequency (d.orientedGT p) h) =
      algebraMap ℂ QuotientCarrier (d.orientedGT p : ℂ) +
      algebraMap ℂ QuotientCarrier (h : ℂ) * directedUnit := by
  rw [directed_as_real_plus_root]
  simp [shiftedGTFrequency, directedUnit, mul_left_comm, mul_comm]

theorem retarded_frequency_displacement (k₂ p h : ℝ) :
    bulkFrequencyArgument k₂ (shiftedGTFrequency p h) =
      ((k₂-p^2+h^2 : ℝ) : ℂ) - ((2*p*h : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [shiftedGTFrequency,bulkFrequencyArgument,pow_two,mul_add,add_mul] <;> ring

/-- The sign of the decaying square-root rim is selected by pγ, even
though both frequencies are approached from Im z > 0. -/
theorem retarded_continuum_rim {β b M₂ k₂ p : ℝ} (hβ : 0 < β)
    (hM : 0 ≤ M₂) (hk : 0 ≤ k₂) (hw : M₂ < p^2-k₂) :
    let w := p^2-k₂
    let y := β * Real.sqrt (w - M₂)
    let t := b - w
    Tendsto (fun h : ℝ => (bulkInverseSymbol β b M₂
      (bulkFrequencyArgument k₂ (shiftedGTFrequency p h)))⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (((t : ℂ) + ((if 0 < p then -y else y : ℝ) : ℂ) * I)⁻¹)) := by
  let w := p^2-k₂
  let u := w-M₂
  let x := fun h => bulkFrequencyArgument k₂ (shiftedGTFrequency p h)
  have hu : 0 < u := sub_pos.mpr hw
  have hx : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 (-(w : ℂ))) := by
    have hc : Continuous x := by unfold x bulkFrequencyArgument shiftedGTFrequency; fun_prop
    convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 2
    simp [x,bulkFrequencyArgument,shiftedGTFrequency,w]
  have hxM : Tendsto (fun h => x h + (M₂ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (-(u : ℂ))) := by
    simpa [u,sub_eq_add_neg,add_comm] using hx.add_const (M₂ : ℂ)
  have him (h : ℝ) : (x h + (M₂ : ℂ)).im = -(2*p*h) := by
    dsimp only [x]
    rw [retarded_frequency_displacement]
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_sub, add_zero]
  have hry : 0 < β * Real.sqrt u := mul_pos hβ (Real.sqrt_pos.mpr hu)
  have hroot : Tendsto (fun h => principalSqrt (x h + (M₂ : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (((if 0 < p then -(Real.sqrt u) else Real.sqrt u : ℝ) : ℂ) * I)) := by
    by_cases hp : 0 < p
    · rw [if_pos hp, Complex.ofReal_neg, neg_mul, mul_comm, ← neg_mul]
      apply principalSqrt_tendsto_lower hu.le hxM
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [him]
      exact neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) hp) hh)
    · have hnp : p < 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt hp) with h | he
        · exact h
        · exfalso
          rw [he] at hw
          nlinarith
      rw [if_neg hp, mul_comm]
      apply principalSqrt_tendsto_upper hu.le hxM
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [him]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mem_Ioi.mp hh).le)
  have hd := (hx.add_const (b : ℂ)).add (hroot.const_mul (β : ℂ))
  have he : -(w : ℂ) + (b : ℂ) + (β : ℂ) *
      (((if 0 < p then -Real.sqrt u else Real.sqrt u : ℝ) : ℂ) * I) =
      ((b - w : ℝ) : ℂ) + ((if 0 < p then -(β * Real.sqrt u) else β * Real.sqrt u : ℝ) : ℂ) * I := by
    by_cases hp : 0 < p <;> simp [hp] <;> ring
  rw [he] at hd
  have hn : ((b-w : ℝ) : ℂ) + ((if 0 < p then -(β * Real.sqrt u) else β * Real.sqrt u : ℝ) : ℂ) * I ≠ 0 := by
    intro hz
    have hz' := congrArg Complex.im hz
    by_cases hp : 0 < p <;> simp [hp, hry.ne'] at hz'
  exact hd.inv₀ hn

/-- Continuum part of the positive normal vacuum noise, defined through
the modulus of the actual retarded propagator in the upper half-plane. -/
def retardedNoiseWeight (β b M₂ k₂ p : ℝ) : ℝ :=
  if M₂ < p^2-k₂ then
    limUnder (𝓝[>] (0 : ℝ)) (fun h : ℝ => ‖(bulkInverseSymbol β b M₂
      (bulkFrequencyArgument k₂ (shiftedGTFrequency p h)))⁻¹‖^2 *
      (β * Real.sqrt (p^2-k₂-M₂)))
  else 0

theorem retarded_noise_density {β b M₂ k₂ : ℝ} (hβ : 0 < β) (hM : 0 ≤ M₂) (hk : 0 ≤ k₂)
    (p : ℝ) :
    retardedNoiseWeight β b M₂ k₂ p = if M₂ < p^2-k₂ then
      Real.pi * bulkBoundaryDensity β (Real.sqrt (p^2-k₂-M₂)) (b-(p^2-k₂)) else 0 := by
  unfold retardedNoiseWeight
  split_ifs with hw
  · let t := b-(p^2-k₂)
    let y := β * Real.sqrt (p^2-k₂-M₂)
    let v := if 0 < p then -y else y
    have hy : 0 < y := mul_pos hβ (Real.sqrt_pos.mpr (sub_pos.mpr hw))
    have H := (((retarded_continuum_rim (b := b) hβ hM hk hw).norm.pow 2).mul_const y).limUnder_eq
    rw [H]
    change ‖((t : ℂ) + (v : ℂ) * I)⁻¹‖^2 * y = Real.pi * (y / (Real.pi * (t^2 + y^2)))
    have hv : v^2 = y^2 := by dsimp [v]; split_ifs <;> ring
    rw [norm_inv, inv_pow, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), hv]
    field_simp [Real.pi_ne_zero, show t^2 + y^2 ≠ 0 by positivity]
  · rfl

end UV.RevisionSpectrum
