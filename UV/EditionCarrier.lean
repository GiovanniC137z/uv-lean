import UV.LockedFourierTransport
import UV.ContinuationVectorialPole

/-! Fixed-support readouts in the revised UV manuscript, pp. 87, 128 and 258.
The GT momentum is a vector. Its signed projection, the transfer frequency
and the calibrated clock energy are different scalar quantities. -/

noncomputable section
open scoped RealInnerProductSpace

namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inverse-length coordinate of a transfer level, at an explicit ℏ. -/
def Plane.carrierFrequency (d : Plane E) (ℏ : ℝ) (Y : E) : ℝ :=
  d.orientedGT ⟪(d.poleUnit : E), Y⟫ / ℏ

/-- Eq. (8.5) with the positive scalar speed and its vector drift kept separate. -/
theorem Plane.clock_energy_frequency (d : Plane E) {ℏ cGT : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < cGT) (Y : E) :
    ⟪d.drift cGT, Y⟫ = ℏ * ‖d.drift cGT‖ * d.carrierFrequency ℏ Y := by
  rw [d.geo_momentum_readout, d.drift_norm hc, Plane.carrierFrequency]
  field_simp

/-- The positive free branch requires both alignment and orientation.
The fixed-axis coefficient keeps its sector sign even for a positive clock energy. -/
theorem Plane.positive_shell_readout (d : Plane E) {p : E} {k : Spatial} {m cGT : ℝ}
    (hc : 0 < cGT) (halign : d.transverse p = 0)
    (hf : 0 ≤ d.orientedGT ⟪(d.poleUnit : E), p⟫)
    (hs : shellSquare ⟪(d.poleUnit : E), p⟫ k = m ^ 2) :
    ⟪(d.poleUnit : E), p⟫ = sectorSign d.s * ‖p‖ ∧
    ‖p‖ = Real.sqrt (‖k‖ ^ 2 + m ^ 2) ∧
    ⟪d.drift cGT, p⟫ = cGT * ‖p‖ ∧ 0 ≤ ⟪d.drift cGT, p⟫ := by
  have hnorm : ‖p‖ = d.orientedGT ⟪(d.poleUnit : E), p⟫ := by
    rw [← abs_of_nonneg hf, Plane.orientedGT, abs_mul, sectorSign_abs, one_mul]
    obtain ⟨t, ht⟩ := (d.alignment_iff p).mp halign
    rw [ht, Plane.poleUnit, real_inner_smul_right, d.inner_carrier_self,
      norm_smul, d.Ghat.property, Real.norm_eq_abs, mul_one, mul_one]
  have hproj : ⟪(d.poleUnit : E), p⟫ = sectorSign d.s * ‖p‖ := by
    rw [hnorm, Plane.orientedGT, ← mul_assoc, ← pow_two, sectorSign_sq, one_mul]
  rw [d.geo_momentum_readout, ← hnorm]
  refine ⟨hproj, ?_, rfl, mul_nonneg hc.le (norm_nonneg p)⟩
  rw [shellSquare, hproj, mul_pow, sectorSign_sq, one_mul] at hs
  rw [show ‖k‖ ^ 2 + m ^ 2 = ‖p‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg p)]

/-- For ordered levels the positive transition energy and squared transfer
frequency are related by calibration. No transfer representation is asserted. -/
theorem Plane.transfer_gap_calibration (d : Plane E) {ℏ cGT : ℝ}
    (hℏ : 0 < ℏ) (hc : 0 < cGT) {lo hi : E}
    (hlt : d.carrierFrequency ℏ lo < d.carrierFrequency ℏ hi) :
    let Δν := d.carrierFrequency ℏ hi - d.carrierFrequency ℏ lo
    let ΔE := ⟪d.drift cGT, hi⟫ - ⟪d.drift cGT, lo⟫
    ΔE = ℏ * cGT * Δν ∧ 0 < ΔE ∧ (ΔE / (ℏ * cGT)) ^ 2 = Δν ^ 2 := by
  dsimp only
  rw [d.clock_energy_frequency hℏ hc, d.clock_energy_frequency hℏ hc,
    d.drift_norm hc, ← mul_sub]
  have h := mul_pos hℏ hc
  exact ⟨rfl, mul_pos h (sub_pos.mpr hlt), by rw [mul_div_cancel_left₀ _ h.ne']⟩

/-- The signed height is recovered by projecting the signed displacement.
The unit vector and positive, unsigned displacement are fixed across branches. -/
theorem Plane.signed_pole_projection (d : Plane E) (ε : Evolution) (height : Height) :
    ⟪(d.poleUnit : E), d.eta ε • d.epsilonVector height⟫ =
      d.eta ε * (height : ℝ) := by
  rw [Plane.epsilonVector, Plane.poleUnit, real_inner_smul_right, real_inner_smul_right,
    d.inner_carrier_self, mul_one]

end UV.SectorPlane
