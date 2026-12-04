import UV.CompletionWilsonSoftRadiusBoundaryResponse

/-! The nonzero physical soft sequence for the actual boundary source.

The integer Fourier label is one along a fixed axis, so its physical
energy is exactly R^{-2}. The return measure is the pushforward of
the same normalized positive-depth law used in the actual photon
expectation. The theorem below concerns the electric Taylor
coefficient of the ordinary joint boundary covariance inverse,
including the actual charged vacuum normalization and common
history integration. It transfers the previously proved uniform
charged Hessian estimate to that constructed observable.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

def softRadiusReturnRealLaw (d : ℝ) : Measure ℝ :=
  (normalizedReturn d).map (Subtype.val : VisitDepth → ℝ)

theorem soft_radius_return_real_probability {d : ℝ} (hd : 0 < d) :
    IsProbabilityMeasure (softRadiusReturnRealLaw d) := by
  letI := normalized_return_probability hd
  exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

theorem soft_radius_return_real_support (d : ℝ) :
    ∀ᵐ L ∂softRadiusReturnRealLaw d, 0 ≤ L := by
  apply (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Ici).mpr
  exact .of_forall fun L : VisitDepth => L.2.le

theorem soft_radius_return_real_transfer (d z : ℝ) :
    (∫ L : ℝ, wilsonBoundaryTransfer L z ^ 2 ∂softRadiusReturnRealLaw d) =
      ∫ L : VisitDepth, wilsonBoundaryTransfer L z ^ 2 ∂normalizedReturn d :=
  (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integral_map _

def softAxialMode (axis : Fin 4) : TorusMode := fun j => if j = axis then 1 else 0

theorem soft_axial_mode_ne_zero (axis : Fin 4) : softAxialMode axis ≠ 0 := by
  intro zero
  have eq := congrFun zero axis
  norm_num [softAxialMode] at eq

theorem soft_radius_axial_energy (R : ℝ) (axis : Fin 4) :
    softRadiusEnergy R (softAxialMode axis) = (1 / R) ^ 2 := by
  have energy : modeEnergy (softAxialMode axis) = 1 := by
    rw [modeEnergy, EuclideanSpace.norm_sq_eq]
    simp [wilsonIntegerMomentum, softAxialMode, apply_ite]
  simp only [softRadiusEnergy, energy, div_pow, one_pow]

/-- At every sufficiently large fixed mass and nonzero electric
coupling, the actual polarized boundary inverse-covariance Taylor
correction remains bounded strictly below zero along the literal
nonzero momentum sequence q=1/R. The history laws may vary with R;
their support and positive zero-field weighting are constructed
inside the preceding source theorem. -/
theorem soft_radius_actual_boundary_soft_sign {w : ℝ} (hw : 0 < w) :
    ∃ M₀ c : ℝ, 0 < M₀ ∧ 0 < c ∧ ∀ {M : ℝ}, M₀ ≤ M →
      ∀ (electric : ℝ), electric ≠ 0 → ∀ {d : ℝ}, 0 < d →
      ∀ {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n),
      Tendsto (fun n => 1 / R n) atTop (𝓝 0) →
      ∀ (axis probe : Fin 4), probe ≠ axis →
      ∀ (η : ℕ → Measure (Fin 4 → HopLength)), (∀ n, IsProbabilityMeasure (η n)) →
      ∀ (ν : ℕ → Measure PhotonSample), (∀ n, IsProbabilityMeasure (ν n)) →
      ∀ (Z : ℕ → IntervalSlot → PhotonSample → ℝ),
      (∀ n, IsRadiusIntervalField (hR n) (ν n) (Z n)) →
      ∀ (hZ : ∀ n, Measurable (fun q : IntervalSlot × PhotonSample => Z n q.1 q.2)),
      ∀ᶠ n in atTop,
        softRadiusBoundaryTaylorCorrection (hR n) M w (hZ n) (η n) (ν n) d
          ⟨softAxialMode axis, soft_axial_mode_ne_zero axis⟩ probe electric ≤
            -(c * electric ^ 2 / M) ∧ -(c * electric ^ 2 / M) < 0 := by
  obtain ⟨M₁, c, hM₁, hc, sign⟩ := soft_history_axial_soft_sign hw
  refine ⟨max M₁ (8 * (1 + w)), c, hM₁.trans_le (le_max_left _ _), hc, ?_⟩
  intro M hM electric he d hd R hR hsoft axis probe hpa η hη ν hν Z field hZ
  have mass : 8 * (1 + w) ≤ M := (le_max_right _ _).trans hM
  letI := soft_radius_return_real_probability hd
  have probability (n : ℕ) : IsProbabilityMeasure (softRadiusHistoryLaw (η n)) := by
    letI := hη n
    exact soft_radius_history_probability (η n)
  have support (n : ℕ) : ∀ᵐ h ∂softRadiusHistoryLaw (η n), ∀ j, h j ∈ Icc (1 : ℝ) 2 :=
    soft_radius_history_support (η n)
  have signed := sign ((le_max_left _ _).trans hM) 1 one_ne_zero
    (softRadiusReturnRealLaw d) (soft_radius_return_real_support d)
    hR hsoft axis probe hpa (fun n => softRadiusHistoryLaw (η n)) probability support
  filter_upwards [signed] with n hn
  letI := hη n
  letI := hν n
  have transverse : softAxialMode axis probe = 0 := by simp only [softAxialMode, if_neg hpa]
  rw [soft_radius_actual_boundary_response (hR n) hd hw.le mass (η n) (field n) (hZ n)
    ⟨softAxialMode axis, soft_axial_mode_ne_zero axis⟩ probe transverse electric,
    soft_radius_axial_energy, ← soft_radius_return_real_transfer]
  simp only [one_pow, mul_one] at hn
  have bound := mul_le_mul_of_nonneg_left hn.1 (sq_nonneg electric)
  have negative := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he) hn.2
  constructor
  · simp only [one_div] at bound ⊢
    convert bound using 1 <;> first | ac_rfl | ring
  · convert negative using 1
    ring

/-- The negative transverse correction on actual jointly measurable Gaussian
interval fields at all radii, with the same normalized return on both ports.
Only the mass, charge, positive return parameter and history laws are inputs. -/
theorem soft_radius_constructed_boundary_soft_sign {w : ℝ} (hw : 0 < w) :
    ∃ M₀ c : ℝ, 0 < M₀ ∧ 0 < c ∧ ∀ {M : ℝ}, M₀ ≤ M →
      ∀ (electric : ℝ), electric ≠ 0 → ∀ {d : ℝ}, 0 < d →
      ∀ {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n),
      Tendsto (fun n => 1 / R n) atTop (𝓝 0) →
      ∀ (axis probe : Fin 4), probe ≠ axis →
      ∀ (η : ℕ → Measure (Fin 4 → HopLength)), (∀ n, IsProbabilityMeasure (η n)) →
      ∃ (ν : ℕ → Measure PhotonSample) (Z : ℕ → IntervalSlot → PhotonSample → ℝ),
        (∀ n, IsProbabilityMeasure (ν n)) ∧
        (∀ n, IsRadiusIntervalField (hR n) (ν n) (Z n)) ∧
        ∃ hZ : ∀ n, Measurable (fun q : IntervalSlot × PhotonSample => Z n q.1 q.2),
        ∀ᶠ n in atTop,
          softRadiusBoundaryTaylorCorrection (hR n) M w (hZ n) (η n) (ν n) d
            ⟨softAxialMode axis, soft_axial_mode_ne_zero axis⟩ probe electric ≤
            -(c * electric ^ 2 / M) ∧ -(c * electric ^ 2 / M) < 0 := by
  obtain ⟨M₀,c,hM₀,hc,sign⟩ := soft_radius_actual_boundary_soft_sign hw
  refine ⟨M₀,c,hM₀,hc,?_⟩
  intro M hM electric he d hd R hR limit axis probe transverse η history
  choose ν Z field using fun n => soft_radius_interval_field (hR n)
  exact ⟨ν, Z, fun n => (field n).1, fun n => (field n).2.1, fun n => (field n).2.2.1,
    sign hM electric he hd hR limit axis probe transverse η history ν (fun n => (field n).1) Z
      (fun n => (field n).2.1) (fun n => (field n).2.2.1)⟩

end UV.WilsonSoft
