import UV.CompletionWilsonSoftAmputation
import UV.CompletionWilsonSoftZeroWeight

/-! The actual measured Wilson source at a physical torus radius.

Every signed interval enters through its full exponential. The inverse
principal multiplier uses k/R, translations use the physical length
divided by R, and the spin matrix and displaced first trace keep the
original physical length. All electric marks are derivatives of this
same source in its full Hilbert--Schmidt norm. The finite matrix is
identified entry by entry before invoking the ordinary Fredholm limit.
-/

noncomputable section
open MeasureTheory Matrix Finset Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

def softRadiusFirstWeight (R M w : ℝ) (h : Fin 4 → ℝ)
    (F : Fin 4 → Bool → Torus → ℂ) : ℂ :=
  ∑ j, ((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R (h j) / M : ℝ) : ℂ) *
    ((∫ x, F j true x ∂Mtorus) + ∫ x, F j false x ∂Mtorus)

def softRadiusMarkHS {R : ℝ} (hR : 1 ≤ R) (M w : ℝ) (h : Fin 4 → ℝ)
    (F : Fin 4 → Bool → WilsonTorusL2) : HSKernel Slot :=
  ∑ j, (
    softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
      j (h j / R) (wilsonVisitSpin j 1 (h j) w) (F j true) +
    softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
      j (-(h j) / R) (wilsonVisitSpin j (-1) (h j) w) (F j false))

def softRadiusSampleSection {ι : Type*} (mode : ι → TorusMode)
    (R M w : ℝ) (h : Fin 4 → ℝ) (F : Fin 4 → Bool → Torus → ℂ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℂ := fun i k =>
  softPrincipalInverse R M (mode i.2) * ∑ j,
    (sampleHop (mode i.2) (mode k.2) j (h j / R) (F j true) *
      wilsonVisitSpin j 1 (h j) w i.1 k.1 +
    sampleHop (mode i.2) (mode k.2) j (-(h j) / R) (F j false) *
      wilsonVisitSpin j (-1) (h j) w i.1 k.1)

def softRadiusSampleWeight (s : Finset TorusMode) (R M w : ℝ) (h : Fin 4 → ℝ)
    (F : Fin 4 → Bool → Torus → ℂ) : ℂ :=
  Complex.exp (softRadiusFirstWeight R M w h F) *
    regularizedDet (softRadiusSampleSection (fun k : s => k.val) R M w h F)

def softRadiusMeasuredSource {R : ℝ} (hR : 1 ≤ R) (M w : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (n : ℕ) (e : ℝ) : TraceKernel Slot :=
  (softRadiusFirstWeight R M w h (fun j b x => phaseMark n e (X j b x)),
    softRadiusMarkHS hR M w h (fun j b => phaseLp (mx j b) (mom j b) n e))

def softRadiusMeasuredWeight {R : ℝ} (hR : 1 ≤ R) (M w : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (e : ℝ) : ℂ := restoredHS (softRadiusMeasuredSource hR M w h mx mom 0 e)

theorem soft_phase_lp_hop {X : Torus → ℝ} (mx : Measurable X)
    (mom : ∀ n : ℕ, MemLp (fun x => |X x| ^ n) 2 Mtorus)
    (n : ℕ) (e : ℝ) (k l : TorusMode) (j : Fin 4) (t : ℝ) :
    hopElement k l j t (phaseLp mx mom n e) =
      sampleHop k l j t (fun x => phaseMark n e (X x)) := by
  have hc := wilson_basis_coefficient (phaseLp mx mom n e) (k - l)
  rw [wilsonFourierBasis.repr_apply_apply, wilson_basis_mode] at hc
  rw [hopElement, hc, sampleHop]
  congr 1
  apply integral_congr_ae
  filter_upwards [show (⇑(phaseLp mx mom n e) : Torus → ℂ) =ᵐ[Mtorus]
      (fun x => phaseMark n e (X x)) from MemLp.coeFn_toLp _] with x hx
  rw [hx]

theorem soft_radius_measured_source_entry {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) {X : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (n : ℕ) (e : ℝ) (i k : Slot) :
    matrixEntry (softRadiusMeasuredSource hR M w h mx mom n e).2 i k =
      softRadiusSampleSection id R M w h (fun j b x => phaseMark n e (X j b x)) i k := by
  simp only [softRadiusMeasuredSource, softRadiusMarkHS, matrixEntry, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_add, Pi.add_apply, soft_fourier_leg_entry,
    softLegEntry, soft_phase_lp_hop, softRadiusSampleSection, id_eq, Finset.mul_sum, mul_add]

theorem soft_radius_source_derivative {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) {X : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (n : ℕ) (e : ℝ) :
    HasDerivAt (softRadiusMeasuredSource hR M w h mx mom n)
      (softRadiusMeasuredSource hR M w h mx mom (n + 1) e) e := by
  apply HasDerivAt.prodMk
  · apply HasDerivAt.fun_sum
    intro j _
    exact ((phase_mean_derivative (mx j true)
      (fun k => (mom j true k).mono_exponent (by norm_num)) n e).add
        (phase_mean_derivative (mx j false)
          (fun k => (mom j false k).mono_exponent (by norm_num)) n e)).const_mul _
  · apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.add
    · exact ((softFourierLeg _ (soft_principal_inverse_square hR M) j (h j / R) _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e
        (charge_derivative (mx j true) (mom j true) n e)
    · exact ((softFourierLeg _ (soft_principal_inverse_square hR M) j (-(h j) / R) _).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e
        (charge_derivative (mx j false) (mom j false) n e)

theorem soft_radius_source_smooth {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) {X : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus) :
    let F := softRadiusMeasuredSource hR M w h mx mom
    ContDiff ℝ (⊤ : ℕ∞) (F 0) ∧ ∀ n : ℕ, iteratedDeriv n (F 0) = F n := by
  intro F
  have d := soft_radius_source_derivative hR M w h mx mom
  have marks (n : ℕ) : iteratedDeriv n (F 0) = F n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ, ih]; exact funext fun e => (d n e).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (fun n _ => ?_), marks⟩
  rw [marks]
  exact fun e => (d n e).differentiableAt

theorem soft_radius_sample_curve_cut {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) {X : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (s : Finset TorusMode) :
    (fun e => softRadiusSampleWeight s R M w h (fun j b x => phaseMark 0 e (X j b x))) =
      restoredCut (spinBox s) ∘ softRadiusMeasuredSource hR M w h mx mom 0 := by
  funext e
  change _ = _ * sectionDet
    (matrixEntry (softRadiusMeasuredSource hR M w h mx mom 0 e).2) (spinBox s)
  rw [spin_det]
  simp only [softRadiusSampleWeight, soft_radius_measured_source_entry]
  rfl

/-- Every finite electric derivative converges to the derivative of
the actual nonlinear measured source at the same physical radius. -/
theorem soft_radius_sample_charge_orders {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) {X : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus) :
    ContDiff ℝ (⊤ : ℕ∞) (softRadiusMeasuredWeight hR M w h mx mom) ∧
      ∀ (n : ℕ) (e : ℝ), Tendsto
        (fun s : Finset TorusMode => iteratedDeriv n
          (fun v => softRadiusSampleWeight s R M w h (fun j b x => phaseMark 0 v (X j b x))) e)
        atTop (𝓝 (iteratedDeriv n (softRadiusMeasuredWeight hR M w h mx mom) e)) := by
  have smooth := smooth_restored_weight (soft_radius_source_smooth hR M w h mx mom).1
  refine ⟨smooth.1, fun n e => ?_⟩
  apply (((smooth.2.2 n).tendsto_at (a := e) (mem_univ _)).comp spin_exhaust).congr
  intro s
  exact congrArg (fun f : ℝ → ℂ => iteratedDeriv n f e)
    (soft_radius_sample_curve_cut hR M w h mx mom s).symm

theorem soft_phase_lp_zero {X : Torus → ℝ} (mx : Measurable X)
    (mom : ∀ n : ℕ, MemLp (fun x => |X x| ^ n) 2 Mtorus) :
    phaseLp mx mom 0 0 = ContinuousMap.toLp 2 Mtorus ℂ (1 : SoftPhaseSpace) := by
  apply Lp.ext
  filter_upwards [show (⇑(phaseLp mx mom 0 0) : Torus → ℂ) =ᵐ[Mtorus]
      (fun x => phaseMark 0 0 (X x)) from MemLp.coeFn_toLp _,
    (1 : SoftPhaseSpace).coeFn_toLp (p := 2) (𝕜 := ℂ) Mtorus] with x hx hy
  rw [hx, hy, soft_charge_mark_at_zero]
  rfl

/-- The measured source's zero-photon point is exactly the previously
constructed positive two-amplitude source at zero amplitude. -/
theorem soft_radius_measured_zero {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus) :
    softRadiusMeasuredSource hR M w h mx mom 0 0 =
      softRestoredSource hR M w e h probe q (0, 0) := by
  apply Prod.ext
  · change softRadiusFirstWeight R M w h (fun j b x => phaseMark 0 0 (X j b x)) =
      softRestoredFirstTrace R M w e h probe q (0, 0)
    rw [soft_restored_first_trace_zero]
    have oneIntegral : (∫ x : Torus, (1 : ℂ) ∂Mtorus) = 1 := by simp
    simp only [softRadiusFirstWeight, soft_charge_mark_at_zero, pow_zero, oneIntegral]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [softRadiusMeasuredSource, softRadiusMarkHS, soft_phase_lp_zero,
      softRestoredSource, softNonlinearHS, soft_link_source_zero]

theorem soft_second_coordinate_chain (s : Finset Slot)
    (F : ℕ → ℝ → TraceKernel Slot)
    (hF : ∀ n t, HasDerivAt (F n) (F (n + 1) t) t) (t : ℝ) :
    let r := fun n => softFiniteCoordinates s (F n t)
    iteratedDeriv 2 (restoredCut s ∘ F 0) t =
      (∑ i, ∑ j, (r 1 i * r 1 j) • softFiniteSecondCoefficient s (F 0 t) i j) +
        ∑ i, r 2 i • softFiniteFirstCoefficient s (F 0 t) i := by
  classical
  intro r
  let C := fun n e => softFiniteCoordinates s (F n e)
  have dC (n : ℕ) (e : ℝ) : HasDerivAt (C n) (C (n + 1) e) e := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (softFiniteCoordinateMap s i).hasFDerivAt.comp_hasDerivAt e (hF n e)
  have eq : restoredCut s ∘ F 0 = softFiniteWeight s ∘ C 0 := by
    funext e
    exact (soft_finite_weight_coordinates s (F 0 e)).symm
  rw [eq, soft_second_curve_chain _ (soft_finite_weight_smooth _) C dC t,
    soft_bilinear_coordinate_sum, soft_linear_coordinate_sum]
  rfl

theorem soft_radius_second_coordinate_sum {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) {X : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (s : Finset TorusMode) :
    let a := fun n => softRadiusMeasuredSource hR M w h mx mom n 0
    let r := fun n => softFiniteCoordinates (spinBox s) (a n)
    iteratedDeriv 2
      (fun e => softRadiusSampleWeight s R M w h (fun j b x => phaseMark 0 e (X j b x))) 0 =
      (∑ i, ∑ j, (r 1 i * r 1 j) • softFiniteSecondCoefficient (spinBox s) (a 0) i j) +
        ∑ i, r 2 i • softFiniteFirstCoefficient (spinBox s) (a 0) i := by
  intro a r
  rw [soft_radius_sample_curve_cut hR M w h mx mom s]
  exact soft_second_coordinate_chain (spinBox s)
    (softRadiusMeasuredSource hR M w h mx mom)
    (soft_radius_source_derivative hR M w h mx mom) 0

end UV.WilsonSoft
