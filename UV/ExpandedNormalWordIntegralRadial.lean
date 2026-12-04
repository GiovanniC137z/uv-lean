import UV.ContinueRoughCurvatureCoordinateFoundation

/-! Exact radial Green identities for arbitrary scalar insertion powers.

The scalar block criterion is proved in `ExpandedNormalWordIntegralShift`.
This file records the source coordinate change before the nonzero-mode
edges are contracted: it retains every vertex, every edge, and its mode.
No heat-kernel representation or block-contraction estimate is assumed
or claimed by these identities.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace UV.ExpandedNormalWord

open UV.RoughCurvature

/-- Vertex density after the exact depth substitution. -/
def depthVertexWeight (p z : ℝ) : ℝ := (1 + 3 * z) ^ ((p - 8) / 3)

/-- The exact radial substitution for an arbitrary real insertion power.
The factor `r ^ (4-p)` includes both adjacent Green endpoint factors. -/
theorem radial_change_arbitrary_power (p : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (4 - p)) * f (collarDepth r)) =
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (depthVertexWeight p z) * f z := by
  have hrange : collarRadius '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact collarRadius_in_unit_interval hz
    · intro hr
      exact ⟨collarDepth r, collarDepth_in_positive_halfline hr,
        collarRadius_depth hr.1⟩
  have hinj : InjOn collarRadius (Ioi (0 : ℝ)) := by
    intro x hx y hy h
    simpa only [collarDepth_radius hx.le, collarDepth_radius hy.le] using
      congrArg collarDepth h
  rw [← hrange, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun z hz => (collar_radius_hasDerivAt hz).hasDerivWithinAt) hinj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hB : 0 < 1 + 3 * z := by linarith [mem_Ioi.mp hz]
  rw [collarDepth_radius hz.le, abs_neg,
    abs_of_nonneg (rpow_nonneg hB.le _), ← mul_assoc,
    ← ENNReal.ofReal_mul (rpow_nonneg hB.le _), collarRadius,
    ← rpow_mul hB.le, ← rpow_add hB, depthVertexWeight]
  congr 2
  ring

/-- The actual charged or neutral radial Green formula, with its original
radial measure normalization. -/
def modeRadialGreen (j : ℤ) (r s : ℝ) : ℝ :=
  if j = 0 then neutralCollarGreen r s
  else UV.CollarEigenmode.green (|(j : ℝ)| / 3) r s

theorem modeRadialGreen_exact (j : ℤ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    modeRadialGreen j r s =
      r ^ 2 * s ^ 2 * collarModeGreen j (collarDepth r) (collarDepth s) := by
  by_cases hj : j = 0
  · subst j
    simpa only [modeRadialGreen, if_pos rfl] using neutral_collar_green_exact hr hs
  · simpa only [modeRadialGreen, if_neg hj] using collar_green_is_actual_charged j hj hr hs

theorem modeRadialGreen_nonneg (j : ℤ) {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ modeRadialGreen j r s := by
  rw [modeRadialGreen_exact j hr.1 hs.1]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (collarModeGreen_nonnegative j (collarDepth_in_positive_halfline hr).le
      (collarDepth_in_positive_halfline hs).le)

/-- The scalar cyclic Green word in the original radial coordinates. -/
def radialGreenWord {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) (r : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i, (r i) ^ (-p i) * modeRadialGreen (mode i) (r i) (r (i + 1))

/-- The same cyclic word after the coordinate change, including all
vertex Jacobians and retaining all mode-dependent Green factors. -/
def depthGreenWord {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) (z : Fin (n + 1) → ℝ) : ℝ :=
  (∏ i, depthVertexWeight (p i) (z i)) *
    ∏ i, collarModeGreen (mode i) (z i) (z (i + 1))

/-- Both endpoints of every cyclic edge are accounted for exactly;
each vertex therefore carries `r^(4-p)` before substitution. -/
theorem radialGreenWord_factorization {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i) :
    radialGreenWord p mode r =
      (∏ i, (r i) ^ (4 - p i)) *
        ∏ i, collarModeGreen (mode i) (collarDepth (r i))
          (collarDepth (r (i + 1))) := by
  have hcyc : (∏ i, (r (i + 1)) ^ 2) = ∏ i, (r i) ^ 2 :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => (r i) ^ 2)
  unfold radialGreenWord
  simp_rw [modeRadialGreen_exact _ (hr _) (hr _), Finset.prod_mul_distrib]
  rw [hcyc]
  have hvertex (i : Fin (n + 1)) :
      (r i) ^ (-p i) * ((r i) ^ 2 * (r i) ^ 2) = (r i) ^ (4 - p i) := by
    rw [← Real.rpow_natCast (r i) 2, ← Real.rpow_add (hr i),
      ← Real.rpow_add (hr i)]
    congr 1
    ring
  calc
    _ = (∏ i, (r i) ^ (-p i) * ((r i) ^ 2 * (r i) ^ 2)) *
        ∏ i, collarModeGreen (mode i) (collarDepth (r i))
          (collarDepth (r (i + 1))) := by
      simp only [Finset.prod_mul_distrib]
      ring
    _ = _ := by simp_rw [hvertex]

theorem depthGreenWord_nonneg {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) (z : Fin (n + 1) → ℝ)
    (hz : ∀ i, 0 ≤ z i) : 0 ≤ depthGreenWord p mode z := by
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i _ => rpow_nonneg (by linarith [hz i]) _
  · exact Finset.prod_nonneg fun i _ =>
      collarModeGreen_nonnegative _ (hz i) (hz (i + 1))

end UV.ExpandedNormalWord
