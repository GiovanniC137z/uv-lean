import UV.WilsonWienerSmoothInverse

/-! A single real length extension gives both Wiener bounds for every
charged momentum, including the finite complement of the Neumann region. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped Matrix.Norms.L2Operator

/-- The same length extension reconstructs the physical inverse on the
preparation box. Its full and subtracted symbols have absolutely convergent
matrix Fourier series, with one constant independent of the charged mode. -/
theorem all_mode_wiener {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) :
    ∃ (R : ℝ → ℝ) (C : ℝ), ContDiff ℝ (⊤ : ℕ∞) R ∧
      (∀ h ∈ Icc (1 : ℝ) 2, R (cos h) = h⁻¹) ∧ 0 < C ∧ ∀ k,
      let p := wilsonPrincipal m w k
      let S : Symbol := fun x => ((p : ℂ) • (1 : DiracMatrix) + extensionHop R w k x)⁻¹
      (∀ h, (∀ j, h j ∈ Icc (1 : ℝ) 2) →
        S (lengthPoint h) = ((p : ℂ) • (1 : DiracMatrix) + wilsonFreeHop w k h)⁻¹) ∧
      Represents (C/p) S ∧ Represents (C/p^2) (fun x => S x - (p : ℂ)⁻¹ • 1) := by
  classical
  obtain ⟨R, sr, box⟩ := reciprocal_cosine_extension
  obtain ⟨B, hB, budget⟩ := uniform_extension_budget sr w
  let p := wilsonPrincipal m w
  let S (k : Frequency) : Symbol := fun x => ((p k : ℂ) • (1 : DiracMatrix) + extensionHop R w k x)⁻¹
  let D (k : Frequency) : Symbol := fun x => S k x - (p k : ℂ)⁻¹ • 1
  have hp (k) : 0 < p k := by dsimp [p, wilsonPrincipal]; positivity
  let smoothS (k) : SmoothLength (S k) := inverse_smooth hm hw sr k
  let smoothD (k) : SmoothLength (D k) :=
    ⟨fun y => (smoothS k).lift y - (p k : ℂ)⁻¹ • 1, (smoothS k).smooth.sub contDiff_const,
      fun y => congrArg (fun A : DiracMatrix => A - (p k : ℂ)⁻¹ • 1) ((smoothS k).read y)⟩
  let A := fun k => ∑' q, ‖mFourierCoeff (S k) q‖
  let E := fun k => ∑' q, ‖mFourierCoeff (D k) q‖
  let low := (low_modes_finite hm hw (2*B)).toFinset
  let cost := fun k => p k * A k + (p k)^2 * E k
  have a0 (k) : 0 ≤ p k * A k := mul_nonneg (hp k).le (tsum_nonneg fun _ => norm_nonneg _)
  have e0 (k) : 0 ≤ (p k)^2 * E k := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  have cost0 (k) : 0 ≤ cost k := add_nonneg (a0 k) (e0 k)
  let L := ∑ k ∈ low, cost k
  have hL : 0 ≤ L := sum_nonneg fun k _ => cost0 k
  let C := 2 + 2*B + L
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨R, C, sr, box, hC, fun k => ?_⟩
  change (∀ h, _ → S k (lengthPoint h) = _) ∧ Represents (C/p k) (S k) ∧ Represents (C/(p k)^2) (D k)
  constructor
  · intro h hh
    simp only [S, extension_on_box box w k h hh, p]
  have bounds : A k ≤ C/p k ∧ E k ≤ C/(p k)^2 := by
    by_cases high : 2*B ≤ p k
    · obtain ⟨s,d⟩ := high_inverse (budget k) hB (hp k) high
      exact ⟨s.coefficient_bound.2.trans (div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (hp k).le),
        d.coefficient_bound.2.trans (div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _))⟩
    · have mem : k ∈ low := (low_modes_finite hm hw (2*B)).mem_toFinset.mpr (lt_of_not_ge high)
      have one : cost k ≤ L := single_le_sum (fun j _ => cost0 j) mem
      rw [le_div_iff₀ (hp k), le_div_iff₀ (sq_pos_of_pos (hp k))]
      dsimp only [C]
      dsimp only [cost] at one
      rw [mul_comm (A k), mul_comm (E k)]
      constructor <;> linarith only [one, hB, a0 k, e0 k]
  exact ⟨⟨_, (smoothS k).summable, bounds.1, haar_reconstruction (smoothS k).continuous (smoothS k).summable⟩,
    ⟨_, (smoothD k).summable, bounds.2, haar_reconstruction (smoothD k).continuous (smoothD k).summable⟩⟩

/-- Bounds on the norms of the actual Haar coefficients of the matrix inverse
and its difference from the principal inverse. -/
theorem all_mode_coefficients {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) :
    ∃ (R : ℝ → ℝ) (C : ℝ), ContDiff ℝ (⊤ : ℕ∞) R ∧
      (∀ h ∈ Icc (1 : ℝ) 2, R (cos h) = h⁻¹) ∧ 0 < C ∧ ∀ k,
      let p := wilsonPrincipal m w k
      let S : Symbol := fun x => ((p : ℂ) • (1 : DiracMatrix) + extensionHop R w k x)⁻¹
      let D : Symbol := fun x => S x - (p : ℂ)⁻¹ • 1
      (Summable (fun q => ‖mFourierCoeff S q‖) ∧ (∑' q, ‖mFourierCoeff S q‖) ≤ C/p) ∧
      (Summable (fun q => ‖mFourierCoeff D q‖) ∧ (∑' q, ‖mFourierCoeff D q‖) ≤ C/p^2) := by
  obtain ⟨R, C, sr, box, pos, modes⟩ := all_mode_wiener hm hw
  exact ⟨R, C, sr, box, pos, fun k => ⟨(modes k).2.1.coefficient_bound, (modes k).2.2.coefficient_bound⟩⟩

end UV.WilsonWiener
