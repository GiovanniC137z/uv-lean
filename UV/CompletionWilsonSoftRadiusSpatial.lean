import UV.CompletionWilsonSoftRadiusBoundaryAverage

/-! Literal Fourier kernels of the physical-radius electric coordinates.

These are the actual trace and compressed matrix observations of the
measured source. They keep the original displaced trace, physical
outgoing inverse multiplier and signed translated spin matrix. The
only random factor in the order-n coordinate is the nth power of the
same real signed interval. Their deterministic kernels are measurable
and bounded uniformly over the allowed history lengths.
-/

noncomputable section
open MeasureTheory Matrix Finset Set
open scoped ComplexConjugate
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge
open private UV.WilsonSoft.boxKernel_measurable from UV.WilsonSoftClosure
open private UV.WilsonCharge.spin_parameter from UV.WilsonChargeMeasured

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

def softRadiusObservationCoefficient (s : Finset Slot) (R M w : ℝ) (h : Fin 4 → ℝ) :
    SoftFiniteObservation s → Fin 4 → Bool → ℂ
  | .inl _, j, _ => ((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R (h j) / M : ℝ) : ℂ)
  | .inr ij, j, b =>
      softPrincipalInverse R M ij.1.val.2 *
        Complex.exp ((((ij.2.val.2 j : ℝ) *
          (if b then h j / R else -(h j) / R) : ℝ) : ℂ) * Complex.I) *
        wilsonVisitSpin j (if b then 1 else -1) (h j) w ij.1.val.1 ij.2.val.1

def softRadiusSpatialMarkKernel (s : Finset Slot) (R M w : ℝ) (h : Fin 4 → ℝ)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) (x : Torus) : ℂ :=
  (-Complex.I) ^ n * softRadiusObservationCoefficient s R M w h o j b *
    conj (torusCharacter (softObservationTransfer s o) x)

def softRadiusSpatialCoordinateWeight (s : Finset Slot) (R M w : ℝ) (h : Fin 4 → ℝ)
    (i : SoftFiniteCoordinate s) (n : ℕ) (j : Fin 4) (b : Bool) (x : Torus) : ℝ :=
  softCoordinateProjection i.2 (softRadiusSpatialMarkKernel s R M w h i.1 n j b x)

theorem soft_radius_spatial_mark_continuous (s : Finset Slot) (R M w : ℝ) (h : Fin 4 → ℝ)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) :
    Continuous (softRadiusSpatialMarkKernel s R M w h o n j b) := by
  unfold softRadiusSpatialMarkKernel
  exact continuous_const.mul (Complex.continuous_conj.comp (torusCharacter _).continuous)

theorem soft_radius_spatial_mark_norm (s : Finset Slot) (R M w : ℝ) (h : Fin 4 → ℝ)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) (x : Torus) :
    ‖softRadiusSpatialMarkKernel s R M w h o n j b x‖ =
      ‖softRadiusObservationCoefficient s R M w h o j b‖ := by
  simp only [softRadiusSpatialMarkKernel, norm_mul, norm_pow, norm_neg, Complex.norm_I,
    one_pow, one_mul, Complex.norm_conj, torusCharacter_point_norm, mul_one]

theorem soft_radius_observation_spatial {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M w : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (o : SoftFiniteObservation s) (n : ℕ) :
    softFiniteObservation s o (softRadiusMeasuredSource hR M w h mx mom n 0) =
      ∑ j, ∑ b : Bool, ∫ x,
        softRadiusSpatialMarkKernel s R M w h o n j b x * (X j b x : ℂ) ^ n ∂Mtorus := by
  classical
  have factor (j : Fin 4) (b : Bool) :
      (∫ x, softRadiusSpatialMarkKernel s R M w h o n j b x * (X j b x : ℂ) ^ n ∂Mtorus) =
        softRadiusObservationCoefficient s R M w h o j b *
          ∫ x, conj (torusCharacter (softObservationTransfer s o) x) *
            (-Complex.I * (X j b x : ℂ)) ^ n ∂Mtorus := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [softRadiusSpatialMarkKernel, mul_pow]
    ring
  simp_rw [factor]
  cases o with
  | inl u =>
    change softRadiusFirstWeight R M w h (fun j b x => phaseMark n 0 (X j b x)) = _
    simp only [softRadiusFirstWeight, soft_charge_mark_at_zero, softObservationTransfer,
      softRadiusObservationCoefficient, soft_character_zero, ContinuousMap.one_apply,
      map_one, one_mul, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro j _
    ring
  | inr ij =>
    change matrixEntry (softRadiusMeasuredSource hR M w h mx mom n 0).2 ij.1.val ij.2.val = _
    rw [soft_radius_measured_source_entry]
    simp only [softRadiusSampleSection, sampleHop, id_eq, soft_charge_mark_at_zero,
      softObservationTransfer, softRadiusObservationCoefficient, Fintype.sum_bool,
      Bool.false_eq_true, if_false, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem soft_radius_spatial_mark_integrable (s : Finset Slot) (R M w : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) :
    Integrable (fun x => softRadiusSpatialMarkKernel s R M w h o n j b x *
      (X j b x : ℂ) ^ n) Mtorus := by
  have hp : Integrable (fun x => (X j b x : ℂ) ^ n) Mtorus := by
    apply ((mom j b n).integrable (by norm_num)).mono'
      (((Complex.continuous_ofReal.measurable.comp (mx j b)).pow_const n).aestronglyMeasurable)
    exact .of_forall fun x => by simp only [Function.comp_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl
  exact hp.bdd_mul' (soft_radius_spatial_mark_continuous s R M w h o n j b).aestronglyMeasurable
    (.of_forall fun x => (soft_radius_spatial_mark_norm s R M w h o n j b x).le)

theorem soft_radius_spatial_coordinate_integrable (s : Finset Slot) (R M w : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (i : SoftFiniteCoordinate s) (n : ℕ) (j : Fin 4) (b : Bool) :
    Integrable (fun x => softRadiusSpatialCoordinateWeight s R M w h i n j b x *
      X j b x ^ n) Mtorus := by
  have hi := (softCoordinateProjection i.2).integrable_comp
    (soft_radius_spatial_mark_integrable s R M w h mx mom i.1 n j b)
  simpa only [Function.comp_apply, ← Complex.ofReal_pow, soft_coordinate_projection_real,
    softRadiusSpatialCoordinateWeight] using hi

theorem soft_radius_coordinate_spatial {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M w : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (i : SoftFiniteCoordinate s) (n : ℕ) :
    softFiniteCoordinates s (softRadiusMeasuredSource hR M w h mx mom n 0) i =
      ∑ j, ∑ b : Bool, ∫ x,
        softRadiusSpatialCoordinateWeight s R M w h i n j b x * X j b x ^ n ∂Mtorus := by
  rw [soft_finite_coordinate_projection, soft_radius_observation_spatial]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  rw [← (softCoordinateProjection i.2).integral_comp_comm
    (soft_radius_spatial_mark_integrable s R M w h mx mom i.1 n j b)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.ofReal_pow, soft_coordinate_projection_real]
  rfl

theorem soft_radius_observation_coefficient_measurable {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset Slot) (R M w : ℝ) (h : Ω → Fin 4 → ℝ)
    (mh : ∀ j, Measurable (fun y => h y j)) (o : SoftFiniteObservation s)
    (j : Fin 4) (b : Bool) :
    Measurable (fun y => softRadiusObservationCoefficient s R M w (h y) o j b) := by
  cases o with
  | inl u =>
    exact Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul ((UV.WilsonSoft.boxKernel_measurable R).comp (mh j))).div_const M)
  | inr ij =>
    have hop : Measurable (fun y => Complex.exp ((((ij.2.val.2 j : ℝ) *
        (if b then h y j / R else -(h y j) / R) : ℝ) : ℂ) * Complex.I)) := by
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    exact (measurable_const.mul hop).mul
      (UV.WilsonCharge.spin_parameter j ij.1.val.1 ij.2.val.1 (if b then 1 else -1) w (mh j))

theorem soft_radius_observation_coefficient_bound {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (o : SoftFiniteObservation s) (j : Fin 4) (b : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Fin 4 → ℝ, (∀ a, h a ∈ Icc (1 : ℝ) 2) →
      ‖softRadiusObservationCoefficient s R M w h o j b‖ ≤ C := by
  cases o with
  | inl u =>
    obtain ⟨C, hC, bound⟩ := soft_radius_trace_slot_uniform hR M w
    exact ⟨C, hC, fun h hh => bound _ (hh j)⟩
  | inr ij =>
    refine ⟨‖softPrincipalInverse R M ij.1.val.2‖ * ((1 + w) / 2), by positivity, ?_⟩
    intro h hh
    have hs : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
    have spin := (wilson_matrix_entry_le_opnorm
      (wilsonVisitSpin j (if b then 1 else -1) (h j) w) ij.1.val.1 ij.2.val.1).trans
        (soft_visit_spin_bound j hs (hh j).1 hw)
    simp only [softRadiusObservationCoefficient, norm_mul]
    have phase : ‖Complex.exp ((((ij.2.val.2 j : ℝ) *
        (if b then h j / R else -(h j) / R) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp]
    rw [phase, mul_one]
    exact mul_le_mul_of_nonneg_left spin (norm_nonneg _)

theorem soft_coordinate_projection_bound (b : Bool) (z : ℂ) :
    ‖softCoordinateProjection b z‖ ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem soft_radius_spatial_coordinate_measurable {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset Slot) (R M w : ℝ) (h : Ω → Fin 4 → ℝ)
    (mh : ∀ j, Measurable (fun y => h y j)) (x : Ω → Torus) (mx : Measurable x)
    (i : SoftFiniteCoordinate s) (n : ℕ) (j : Fin 4) (b : Bool) :
    Measurable (fun y => softRadiusSpatialCoordinateWeight s R M w (h y) i n j b (x y)) :=
  (softCoordinateProjection i.2).continuous.measurable.comp
    (((soft_radius_observation_coefficient_measurable s R M w h mh i.1 j b).const_mul _).mul
      (Complex.continuous_conj.measurable.comp ((torusCharacter _).continuous.measurable.comp mx)))

theorem soft_radius_spatial_coordinate_bound {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (i : SoftFiniteCoordinate s) (n : ℕ) (j : Fin 4) (b : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Fin 4 → ℝ, (∀ a, h a ∈ Icc (1 : ℝ) 2) →
      ∀ x, ‖softRadiusSpatialCoordinateWeight s R M w h i n j b x‖ ≤ C := by
  obtain ⟨C, hC, bound⟩ := soft_radius_observation_coefficient_bound hR s M hw i.1 j b
  refine ⟨C, hC, fun h hh x => ?_⟩
  exact (soft_coordinate_projection_bound _ _).trans
    ((soft_radius_spatial_mark_norm s R M w h i.1 n j b x).trans_le (bound h hh))

end UV.WilsonSoft
