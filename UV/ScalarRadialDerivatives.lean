import UV.ScalarLineWidth

/-! Derivatives of the literal radial scalar line, both in closed form and
as moments of its actual positive proper-time measure. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace UV

theorem kernel_radial_hasDerivAt (a M : ℝ) {u : ℝ} (hu : u + M ^ 2 ≠ 0) :
    HasDerivAt (kernel a M) (-a / (2 * sqrt (u + M ^ 2)) * kernel a M u) u := by
  have h := (((((hasDerivAt_id u).add_const (M ^ 2)).sqrt hu).sub_const M).const_mul (-a)).exp
  convert h using 1
  simp only [kernel, depthProfile, one_div, id_eq]
  ring

theorem scalarRadialLine_hasDerivAt (a M m : ℝ) {u : ℝ}
    (hM : u + M ^ 2 ≠ 0) (hm : u + m ^ 2 ≠ 0) :
    HasDerivAt (scalarRadialLine a M m)
      (-scalarRadialLine a M m u * (a / (2 * sqrt (u + M ^ 2)) + 1 / (u + m ^ 2))) u := by
  have h := (kernel_radial_hasDerivAt a M hM).div ((hasDerivAt_id u).add_const (m ^ 2)) hm
  convert h using 1
  simp only [scalarRadialLine, id_eq]
  field_simp
  ring

theorem scalarRadialLine_derivative (a : ℝ) {M m u : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hu : 0 ≤ u) :
    deriv (scalarRadialLine a M m) u =
      -scalarRadialLine a M m u * (a / (2 * sqrt (u + M ^ 2)) + 1 / (u + m ^ 2)) :=
  (scalarRadialLine_hasDerivAt a M m (by positivity) (by positivity)).deriv

theorem scalarRadialLine_iteratedDeriv {a M m u : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (hu : 0 < u) (n : ℕ) :
    iteratedDeriv n (scalarRadialLine a M m) u =
      (-1 : ℝ) ^ n * positiveRealMoment
        (scalarLineWidthMeasure (oqedHeatMeasure a M) m) n u := by
  let R := min (M ^ 2) (m ^ 2)
  have hR : 0 < R := lt_min (sq_pos_of_pos hM) (sq_pos_of_pos hm)
  have hp := scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
    (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m
  have hexp : ∀ s : ℝ, 0 < s → s < R → Integrable (fun w => exp (s * w))
      (scalarLineWidthMeasure (oqedHeatMeasure a M) m) := by
    intro s _ hs
    exact oqedLineWidthMeasure_exponential_integrable
      (hs.le.trans (min_le_left _ _)) (hs.trans_le (min_le_right _ _))
  have he : scalarRadialLine a M m =ᶠ[𝓝 u]
      positiveRealLaplace (scalarLineWidthMeasure (oqedHeatMeasure a M) m) := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    exact scalarRadialLine_eq_laplace ha.le hm hv.le M
  rw [he.iteratedDeriv_eq n]
  exact positive_real_laplace_iteratedDeriv hR hp hexp n (by linarith)

theorem scalarLineWidth_moment_integrable {a M m u : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (hu : 0 ≤ u) (n : ℕ) :
    Integrable (fun w => w ^ n * exp (-w * u))
      (scalarLineWidthMeasure (oqedHeatMeasure a M) m) := by
  have hR : 0 < min (M ^ 2) (m ^ 2) := lt_min (sq_pos_of_pos hM) (sq_pos_of_pos hm)
  apply positive_real_moment_integrable hR
    (scalarLineWidthMeasure_positive (oqedHeatMeasure a M)
      (oqedHeatMeasure_no_negative ha M) (oqedHeatMeasure_no_atom_zero ha M) m)
    (fun s _ hs => oqedLineWidthMeasure_exponential_integrable
      (hs.le.trans (min_le_left _ _)) (hs.trans_le (min_le_right _ _))) n
  linarith

end UV
