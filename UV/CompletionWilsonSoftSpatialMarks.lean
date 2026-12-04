import UV.CompletionWilsonSoftFiniteJetCoordinates
import UV.CompletionWilsonSoftNonlinearPhase
import Lean.Util.CollectAxioms

/-! Literal spatial kernels of the finite Wilson electric coordinates.

The trace coordinate and every compressed Fourier-spin entry are
written using their original displaced trace, principal inverse,
signed translation and spin coefficient. At electric order `n`, the
only random factor in each integral is the real power `X^n`; the
factor `(-i)^n` belongs to the deterministic kernel. In particular,
orders one and two are respectively linear interval marks and the
actual quadratic contact marks of the same nonlinear source.
-/

noncomputable section
open MeasureTheory Finset Matrix
open scoped ComplexConjugate
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

def softObservationTransfer (s : Finset Slot) : SoftFiniteObservation s → TorusMode
  | .inl _ => 0
  | .inr ij => ij.1.val.2 - ij.2.val.2

def softObservationCoefficient (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ) :
    SoftFiniteObservation s → Fin 4 → Bool → ℂ
  | .inl _, j, _ => (g : ℂ) * ((-2 * w * wilsonDisplacedKernel (h j) / (m + 4 * w) : ℝ) : ℂ)
  | .inr ij, j, b =>
      (g : ℂ) * (wilsonPrincipal m w ij.1.val.2 : ℂ)⁻¹ *
        Complex.exp ((((ij.2.val.2 j : ℝ) * (if b then h j else -h j) : ℝ) : ℂ) * Complex.I) *
        wilsonVisitSpin j (if b then 1 else -1) (h j) w ij.1.val.1 ij.2.val.1

def softSpatialMarkKernel (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) (x : Torus) : ℂ :=
  (-Complex.I) ^ n * softObservationCoefficient s m w g h o j b *
    conj (torusCharacter (softObservationTransfer s o) x)

def softCoordinateProjection (b : Bool) : ℂ →L[ℝ] ℝ :=
  if b then Complex.imCLM else Complex.reCLM

def softSpatialCoordinateWeight (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    (i : SoftFiniteCoordinate s) (n : ℕ) (j : Fin 4) (b : Bool) (x : Torus) : ℝ :=
  softCoordinateProjection i.2 (softSpatialMarkKernel s m w g h i.1 n j b x)

theorem soft_finite_coordinate_projection (s : Finset Slot) (a : TraceKernel Slot)
    (i : SoftFiniteCoordinate s) :
    softFiniteCoordinates s a i = softCoordinateProjection i.2 (softFiniteObservation s i.1 a) := by
  rcases i with ⟨o, b⟩
  cases b <;> rfl

theorem soft_spatial_mark_continuous (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) :
    Continuous (softSpatialMarkKernel s m w g h o n j b) := by
  unfold softSpatialMarkKernel
  exact continuous_const.mul (Complex.continuous_conj.comp (torusCharacter _).continuous)

theorem soft_spatial_mark_norm (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) (x : Torus) :
    ‖softSpatialMarkKernel s m w g h o n j b x‖ = ‖softObservationCoefficient s m w g h o j b‖ := by
  simp only [softSpatialMarkKernel, norm_mul, norm_pow, norm_neg, Complex.norm_I,
    one_pow, one_mul, Complex.norm_conj, torusCharacter_point_norm, mul_one]

/-- The complex observation is the original signed Fourier integral.
No trace or matrix coordinate is replaced by an assumed linear map. -/
theorem soft_physical_observation_spatial (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (o : SoftFiniteObservation s) (n : ℕ) :
    softFiniteObservation s o (physicalSource m w g h mx mom n 0) =
      ∑ j, ∑ b : Bool, ∫ x,
        softSpatialMarkKernel s m w g h o n j b x * (X j b x : ℂ) ^ n ∂Mtorus := by
  classical
  have factor (j : Fin 4) (b : Bool) :
      (∫ x, softSpatialMarkKernel s m w g h o n j b x * (X j b x : ℂ) ^ n ∂Mtorus) =
        softObservationCoefficient s m w g h o j b *
          ∫ x, conj (torusCharacter (softObservationTransfer s o) x) *
            (-Complex.I * (X j b x : ℂ)) ^ n ∂Mtorus := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [softSpatialMarkKernel, mul_pow]
    ring
  simp_rw [factor]
  cases o with
  | inl u =>
    change (physicalSource m w g h mx mom n 0).1 = _
    rw [soft_physical_trace_mark_zero]
    simp only [softObservationTransfer, softObservationCoefficient, soft_character_zero, ContinuousMap.one_apply, map_one, one_mul,
      Fintype.sum_bool, wilsonFirstWeight,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  | inr ij =>
    change matrixEntry (physicalSource m w g h mx mom n 0).2 ij.1.val ij.2.val = _
    rw [soft_physical_kernel_mark_zero]
    simp only [sampleSection, sampleHop, id_eq, softObservationTransfer,
      softObservationCoefficient, Fintype.sum_bool, Bool.false_eq_true, if_false,
      if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem soft_spatial_mark_integrable (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (o : SoftFiniteObservation s) (n : ℕ) (j : Fin 4) (b : Bool) :
    Integrable (fun x => softSpatialMarkKernel s m w g h o n j b x *
      (X j b x : ℂ) ^ n) Mtorus := by
  have hp : Integrable (fun x => (X j b x : ℂ) ^ n) Mtorus := by
    apply ((mom j b n).integrable (by norm_num)).mono'
      (((Complex.continuous_ofReal.measurable.comp (mx j b)).pow_const n).aestronglyMeasurable)
    exact .of_forall fun x => by simp only [Function.comp_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl
  exact hp.bdd_mul' (soft_spatial_mark_continuous s m w g h o n j b).aestronglyMeasurable
    (.of_forall fun x => (soft_spatial_mark_norm s m w g h o n j b x).le)

theorem soft_coordinate_projection_real (b : Bool) (z : ℂ) (x : ℝ) :
    softCoordinateProjection b (z * (x : ℂ)) = softCoordinateProjection b z * x := by
  cases b <;> simp [softCoordinateProjection, Complex.mul_re, Complex.mul_im]

theorem soft_spatial_coordinate_integrable (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (i : SoftFiniteCoordinate s) (n : ℕ) (j : Fin 4) (b : Bool) :
    Integrable (fun x => softSpatialCoordinateWeight s m w g h i n j b x *
      X j b x ^ n) Mtorus := by
  have hi := (softCoordinateProjection i.2).integrable_comp
    (soft_spatial_mark_integrable s m w g h mx mom i.1 n j b)
  simpa only [Function.comp_apply, ← Complex.ofReal_pow, soft_coordinate_projection_real,
    softSpatialCoordinateWeight] using hi

/-- Every actual real finite coordinate has its explicit spatial
kernel. Thus the two first marks in the finite Hessian use two
separately integrated interval positions, while a contact has two
marks at the same position. -/
theorem soft_physical_coordinate_spatial (s : Finset Slot) (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (i : SoftFiniteCoordinate s) (n : ℕ) :
    softFiniteCoordinates s (physicalSource m w g h mx mom n 0) i =
      ∑ j, ∑ b : Bool, ∫ x,
        softSpatialCoordinateWeight s m w g h i n j b x * X j b x ^ n ∂Mtorus := by
  rw [soft_finite_coordinate_projection, soft_physical_observation_spatial]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  rw [← (softCoordinateProjection i.2).integral_comp_comm
    (soft_spatial_mark_integrable s m w g h mx mom i.1 n j b)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.ofReal_pow, soft_coordinate_projection_real]
  rfl

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson spatial-mark audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_finite_coordinate_projection,
    `UV.WilsonSoft.soft_spatial_mark_continuous,
    `UV.WilsonSoft.soft_spatial_mark_norm,
    `UV.WilsonSoft.soft_physical_observation_spatial,
    `UV.WilsonSoft.soft_spatial_mark_integrable,
    `UV.WilsonSoft.soft_coordinate_projection_real,
    `UV.WilsonSoft.soft_spatial_coordinate_integrable,
    `UV.WilsonSoft.soft_physical_coordinate_spatial]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson spatial-mark root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson spatial-mark axiom {dependency}"
  Lean.logInfo m!"Wilson spatial-mark roots passed: {roots.size}"
  Lean.logInfo m!"Wilson spatial-mark namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson spatial-mark transitive axioms: {state.axioms.toList}"
