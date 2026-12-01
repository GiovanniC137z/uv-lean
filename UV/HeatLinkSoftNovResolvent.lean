import UV.HeatLinkRoutedWords

/-! Uniform mass estimates for the regular part of the free heat-link
resolvent. Here the width is the positive square root of the heat scale. -/
noncomputable section
namespace UV.HeatLinkMarks
open Real UV.SectorPlane
open scoped Matrix.Norms.L2Operator

/-- Fourier symbol remaining after the identity delta kernel is split off. -/
def resolventRemainder (v σ : ℝ) (k : OSFourSpace) : DiracMatrix :=
  propagator v σ k - (v:ℂ)⁻¹ • (1:DiracMatrix)

theorem free_heat_resolvent_split {v : ℝ} (hv : 0<v) (σ : ℝ) (k : OSFourSpace) :
    resolventRemainder v σ k = -(v:ℂ)⁻¹ • (propagator v σ k * kinetic σ k) := by
  let w := exp (-(σ^2*‖k‖^2)) • k
  let R := propagator v σ k
  have hR : R = freeDiracPropagator v w := by
    simpa only [R,w,propagator,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using
      (locked_free_inverse hv σ (UV.HeatMaxwell.heatSectorCoordinates.symm k)).1
  have hD : freeDiracSymbol v w = (v:ℂ) • (1:DiracMatrix)+kinetic σ k := by
    change compressedCliffordVertex w + _ = _
    rw [add_comm,kinetic,←map_smul]
  have he : (v:ℂ) • R + R * kinetic σ k = 1 := by
    have h := freeDiracPropagator_mul_symbol hv w
    rw [←hR,hD,mul_add,Matrix.mul_smul,mul_one] at h
    exact h
  have hv' : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  change R-(v:ℂ)⁻¹ • (1:DiracMatrix) = _
  rw [←he,smul_add,inv_smul_smul₀ hv',neg_smul]
  abel

/-- The regular part costs two inverse mass powers uniformly in the
continuum momentum. The exact Gaussian envelope is retained. -/
theorem free_heat_resolvent_remainder_bound {v : ℝ} (hv : 0<v) (σ : ℝ) (k : OSFourSpace) :
    v^2*‖resolventRemainder v σ k‖ ≤ exp (-(σ^2*‖k‖^2))*‖k‖ := by
  rw [free_heat_resolvent_split hv,norm_smul,norm_neg,norm_inv,Complex.norm_real,Real.norm_of_nonneg hv.le]
  have h := (norm_mul_le (propagator v σ k) (kinetic σ k)).trans
    (mul_le_mul_of_nonneg_right (propagator_norm hv σ k) (norm_nonneg _))
  have he : ‖kinetic σ k‖ = exp (-(σ^2*‖k‖^2))*‖k‖ := by
    rw [kinetic,norm_smul,Real.norm_of_nonneg (exp_pos _).le,compressed_clifford_norm]
  rw [←he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le)) (sq_nonneg v)).trans_eq
  field_simp

/-- All zeroth-derivative polynomial weights of the regular Fourier
symbol are uniform over every positive auxiliary mass. -/
theorem free_heat_resolvent_weighted {σ : ℝ} (hσ : 0<σ) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v : ℝ, 0<v → ∀ k : OSFourSpace,
      (1+‖σ • k‖)^N * (v^2*‖resolventRemainder v σ k‖) ≤ C := by
  let B := 2^N * (Finset.Iic (N,0)).sup (fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2) unitKinetic
  have h (x : OSFourSpace) : (1+‖x‖)^N * ‖unitKinetic x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m:=(N,0)) (le_refl N) (le_refl 0) unitKinetic x
  have hB : 0≤B := (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)).trans (h 0)
  refine ⟨σ⁻¹*B,mul_nonneg (inv_nonneg.mpr hσ.le) hB,?_⟩
  intro v hv k
  have he : exp (-(σ^2*‖k‖^2))*‖k‖=‖kinetic σ k‖ := by
    rw [kinetic,norm_smul,Real.norm_of_nonneg (exp_pos _).le,compressed_clifford_norm]
  apply (mul_le_mul_of_nonneg_left (free_heat_resolvent_remainder_bound hv σ k) (by positivity)).trans
  rw [he,kinetic_scaled hσ,norm_smul (σ⁻¹),Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _) (inv_nonneg.mpr hσ.le)

end UV.HeatLinkMarks
