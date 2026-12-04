import UV.CompletionWilsonSoftRadiusCoordinateWick

/-! The literal finite nonlinear source and its connected quadratic coefficient.

The coefficient functions below are the first and second derivatives
of the actual restored finite determinant at its actual zero-field
source. Every trace/matrix coordinate is contracted by its physical
Haar kernel. Thus the final equation concerns the second electric
derivative of the original finite source itself, with the same
vacuum subtraction, rather than an independently specified graph
or polynomial. The Taylor factor one half is left explicit for the
subsequent normalized boundary observable.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

def softRadiusQuadraticCoordinateValue (s : Finset Slot) {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (g : WilsonGeometry) (r : ℕ → SoftFiniteCoordinate s → ℝ) : ℂ :=
  (∑ i, ∑ j, (r 1 i * r 1 j) •
    softFiniteSecondCoefficient s (softRadiusZeroSource hR M w (fun a => (g.2 a : ℝ))) i j) +
    ∑ i, r 2 i • softFiniteFirstCoefficient s
      (softRadiusZeroSource hR M w (fun a => (g.2 a : ℝ))) i

theorem soft_radius_projected_coordinate_actual {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M w : ℝ) (g : WilsonGeometry)
    (Z : IntervalSlot → PhotonSample → ℝ) (z : PhotonSample × PhotonSample)
    (mx : ∀ j b, Measurable (fun x => softRadiusJointReadout R Z g z (.inl (j, b, x))))
    (mom : ∀ j b (n : ℕ), MemLp
      (fun x => |softRadiusJointReadout R Z g z (.inl (j, b, x))| ^ n) 2 Mtorus)
    (n : ℕ) (i : SoftFiniteCoordinate s) :
    softFiniteCoordinates s (softRadiusMeasuredSource hR M w (fun a => (g.2 a : ℝ)) mx mom n 0) i =
      softRadiusProjectedCoordinate s R M w Z g z n i := by
  rw [soft_radius_coordinate_spatial]
  simp only [softRadiusProjectedCoordinate, Fintype.sum_prod_type,
    softRadiusProjectedMark, softRadiusCoordinateKernel]

theorem soft_radius_quadrature_coordinate_actual {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M w : ℝ) (g : WilsonGeometry)
    (p : TorusMode) (probe : Fin 4) (a : ℂ) (n : ℕ) (i : SoftFiniteCoordinate s) :
    softFiniteCoordinates s
      (softRadiusQuadratureSource hR M w (fun b => (g.2 b : ℝ)) p probe a n 0) i =
      softRadiusQuadratureCoordinate s R M w g p probe a n i := by
  rw [softRadiusQuadratureSource, soft_radius_coordinate_spatial]
  simp only [softRadiusQuadratureCoordinate, Fintype.sum_prod_type,
    softRadiusProjectedQuadrature, softRadiusCoordinateKernel]
  simp_rw [← soft_quadrature_profile_interval]

/-- The deterministic right-hand side of the connected Wick identity
is the actual finite source differentiated along the amputated real
quadrature, with its exact Hermitian amplitudes. -/
theorem soft_radius_quadratic_coordinate_quadrature {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M w : ℝ) (g : WilsonGeometry)
    (p : TorusMode) (probe : Fin 4) (a : ℂ) :
    softRadiusQuadraticCoordinateValue s hR M w g
      (softRadiusQuadratureCoordinate s R M w g p probe a) =
      iteratedDeriv 2 (fun e : ℝ => softNonlinearCutWeight hR M w 1
        (fun b => (g.2 b : ℝ)) probe p s (e • softQuadratureAmplitudes a)) 0 := by
  let h := fun b => (g.2 b : ℝ)
  let F := softRadiusQuadratureSource hR M w h p probe a
  have diff (n : ℕ) (e : ℝ) : HasDerivAt (F n) (F (n + 1) e) e :=
    soft_radius_source_derivative hR M w h
      (fun j b => (soft_quadrature_profile_continuous h p probe a j b).measurable)
      (soft_quadrature_profile_moments h p probe a) n e
  have curve : restoredCut s ∘ F 0 = fun e : ℝ =>
      softNonlinearCutWeight hR M w 1 h probe p s (e • softQuadratureAmplitudes a) := by
    funext e
    rw [Function.comp_apply, show F 0 e = _ from soft_radius_quadrature_source hR M w h p probe a e]
    rfl
  have zero : F 0 0 = softRadiusZeroSource hR M w h :=
    soft_radius_measured_zero hR M w 1 h 0 0 _ _
  have fact := soft_second_coordinate_chain s F diff 0
  rw [curve, zero] at fact
  simpa only [F, h, soft_radius_quadrature_coordinate_actual,
    softRadiusQuadraticCoordinateValue] using fact.symm

theorem soft_radius_quadratic_coordinate_amputation {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    {p : TorusMode} (hp : p ≠ 0) (probe : Fin 4) (hpj : p probe = 0) (a : ℂ) :
    let ρ := (normalizedReturn d).prod η
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    let F := fun t : WilsonGeometry × PhotonSample × PhotonSample =>
      (softRadiusCenteredBoundary hR Z t.1 A A t.2 : ℂ) *
        softRadiusQuadraticCoordinateValue s hR M w t.1
          (softRadiusProjectedCoordinate s R M w Z t.1 t.2)
    let G := fun g => ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 : ℝ) : ℂ) *
      softRadiusQuadraticCoordinateValue s hR M w g
        (softRadiusQuadratureCoordinate s R M w g p probe a)
    Integrable F (ρ.prod (ν.prod ν)) ∧ Integrable G ρ ∧
      (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F t ∂ρ.prod (ν.prod ν)) = ∫ g, G g ∂ρ := by
  classical
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro ρ A F G
  let h := fun g : WilsonGeometry => fun j => (g.2 j : ℝ)
  have mh : Measurable h := measurable_pi_lambda _ fun j =>
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
  let B := fun i j g => softFiniteSecondCoefficient s (softRadiusZeroSource hR M w (h g)) i j
  let D := fun i g => softFiniteFirstCoefficient s (softRadiusZeroSource hR M w (h g)) i
  let F₂ := fun i j (t : WilsonGeometry × PhotonSample × PhotonSample) => B i j t.1 *
    ((softRadiusCenteredBoundary hR Z t.1 A A t.2 *
      (softRadiusProjectedCoordinate s R M w Z t.1 t.2 1 i *
        softRadiusProjectedCoordinate s R M w Z t.1 t.2 1 j) : ℝ) : ℂ)
  let G₂ := fun i j g => B i j g * ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
    (softRadiusQuadratureCoordinate s R M w g p probe a 1 i *
      softRadiusQuadratureCoordinate s R M w g p probe a 1 j) : ℝ) : ℂ)
  let F₁ := fun i (t : WilsonGeometry × PhotonSample × PhotonSample) => D i t.1 *
    ((softRadiusCenteredBoundary hR Z t.1 A A t.2 *
      softRadiusProjectedCoordinate s R M w Z t.1 t.2 2 i : ℝ) : ℂ)
  let G₁ := fun i g => D i g * ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
    softRadiusQuadratureCoordinate s R M w g p probe a 2 i : ℝ) : ℂ)
  have pair (i j : SoftFiniteCoordinate s) :
      Integrable (F₂ i j) (ρ.prod (ν.prod ν)) ∧ Integrable (G₂ i j) ρ ∧
        (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F₂ i j t ∂ρ.prod (ν.prod ν)) = ∫ g, G₂ i j g ∂ρ := by
    obtain ⟨mb, C, hC, cap⟩ := soft_radius_second_coefficient_control hR s M hw i j
    exact soft_radius_coordinate_amputated_pair hR hd s M hw η field hZ hp probe hpj a i j
      (B i j) (mb.comp mh) hC (fun g => cap _ (fun k => (g.2 k).2))
  have contact (i : SoftFiniteCoordinate s) :
      Integrable (F₁ i) (ρ.prod (ν.prod ν)) ∧ Integrable (G₁ i) ρ ∧
        (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F₁ i t ∂ρ.prod (ν.prod ν)) = ∫ g, G₁ i g ∂ρ := by
    obtain ⟨mb, C, hC, cap⟩ := soft_radius_first_coefficient_control hR s M hw i
    exact soft_radius_coordinate_amputated_contact hR hd s M hw η field hZ hp probe hpj a i
      (D i) (mb.comp mh) hC (fun g => cap _ (fun k => (g.2 k).2))
  have fexpand : F = fun t => (∑ i, ∑ j, F₂ i j t) + ∑ i, F₁ i t := by
    funext t
    simp only [F, F₂, F₁, B, D, h, softRadiusQuadraticCoordinateValue,
      Complex.real_smul, Complex.ofReal_mul, mul_add, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  have gexpand : G = fun g => (∑ i, ∑ j, G₂ i j g) + ∑ i, G₁ i g := by
    funext g
    simp only [G, G₂, G₁, B, D, h, softRadiusQuadraticCoordinateValue,
      Complex.real_smul, Complex.ofReal_mul, mul_add, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  have fi (i) : Integrable (fun t => ∑ j, F₂ i j t) (ρ.prod (ν.prod ν)) :=
    integrable_finset_sum _ fun j _ => (pair i j).1
  have gi (i) : Integrable (fun g => ∑ j, G₂ i j g) ρ :=
    integrable_finset_sum _ fun j _ => (pair i j).2.1
  have f₂ := integrable_finset_sum univ fun i _ => fi i
  have g₂ := integrable_finset_sum univ fun i _ => gi i
  have f₁ := integrable_finset_sum univ fun i _ => (contact i).1
  have g₁ := integrable_finset_sum univ fun i _ => (contact i).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [fexpand]
    exact f₂.add f₁
  · rw [gexpand]
    exact g₂.add g₁
  rw [fexpand, gexpand, integral_add f₂ f₁, integral_add g₂ g₁, mul_add]
  congr 1
  · rw [integral_finset_sum _ (fun i _ => fi i), integral_finset_sum _ (fun i _ => gi i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => (pair i j).1),
      integral_finset_sum _ (fun j _ => (pair i j).2.1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (pair i j).2.2
  · rw [integral_finset_sum _ (fun i _ => (contact i).1),
      integral_finset_sum _ (fun i _ => (contact i).2.1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (contact i).2.2

/-- One common full-probability event identifies the quadratic
coordinate expression with the actual finite source derivative. -/
theorem soft_radius_finite_second_coordinate_ae {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (s : Finset TorusMode) (M w : ℝ)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2)) :
    let ρ := (normalizedReturn d).prod η
    ∀ᵐ t : WilsonGeometry × PhotonSample × PhotonSample ∂ρ.prod (ν.prod ν),
      iteratedDeriv 2 (fun e : ℝ => softRadiusSampleWeight s R M w
        (fun b => (t.1.2 b : ℝ))
        (fun j b x => phaseMark 0 e (softRadiusJointReadout R Z t.1 t.2 (.inl (j, b, x))))) 0 =
        softRadiusQuadraticCoordinateValue (spinBox s) hR M w t.1
          (softRadiusProjectedCoordinate (spinBox s) R M w Z t.1 t.2) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro ρ
  have pres := (MeasurePreserving.id ρ).prod (measurePreserving_fst (μ := ν) (ν := ν))
  have good := pres.quasiMeasurePreserving.ae
    (soft_radius_prepared_spatial_moments hR hd η field hZ).2
  filter_upwards [good] with t ht
  have mx (j : Fin 4) (b : Bool) :
      Measurable (fun x => softRadiusJointReadout R Z t.1 t.2 (.inl (j, b, x))) :=
    (soft_radius_prepared_interval_measurable R hZ j b).comp
      ((measurable_const (a := ((t.1, t.2.1) : PreparedSample))).prodMk measurable_id)
  have mom (j : Fin 4) (b : Bool) (n : ℕ) :
      MemLp (fun x => |softRadiusJointReadout R Z t.1 t.2 (.inl (j, b, x))| ^ n) 2 Mtorus := ht j b n
  have fact := soft_radius_second_coordinate_sum hR M w (fun b => (t.1.2 b : ℝ)) mx mom s
  have zero := soft_radius_measured_zero hR M w 1 (fun b => (t.1.2 b : ℝ)) 0 0 mx mom
  simp only [soft_radius_projected_coordinate_actual, zero, softRadiusZeroSource,
    softRadiusQuadraticCoordinateValue] at fact ⊢
  exact fact

/-- The actual finite determinant has the required connected
second-order boundary identity, including the restored trace and
all contact and exchange coordinate terms. -/
theorem soft_radius_finite_source_connected_second {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (s : Finset TorusMode) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    {p : TorusMode} (hp : p ≠ 0) (probe : Fin 4) (hpj : p probe = 0) (a : ℂ) :
    let ρ := (normalizedReturn d).prod η
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    let F := fun t : WilsonGeometry × PhotonSample × PhotonSample =>
      (softRadiusCenteredBoundary hR Z t.1 A A t.2 : ℂ) *
        iteratedDeriv 2 (fun e : ℝ => softRadiusSampleWeight s R M w
          (fun b => (t.1.2 b : ℝ))
          (fun j b x => phaseMark 0 e (softRadiusJointReadout R Z t.1 t.2 (.inl (j, b, x))))) 0
    let G := fun g => ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 : ℝ) : ℂ) *
      iteratedDeriv 2 (fun e : ℝ => softNonlinearCutWeight hR M w 1
        (fun b => (g.2 b : ℝ)) probe p (spinBox s) (e • softQuadratureAmplitudes a)) 0
    Integrable F (ρ.prod (ν.prod ν)) ∧ Integrable G ρ ∧
      (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F t ∂ρ.prod (ν.prod ν)) = ∫ g, G g ∂ρ := by
  intro ρ A F G
  have result := soft_radius_quadratic_coordinate_amputation hR hd (spinBox s) M hw η field hZ hp probe hpj a
  have eq : F =ᵐ[ρ.prod (ν.prod ν)] (fun t => (softRadiusCenteredBoundary hR Z t.1 A A t.2 : ℂ) *
      softRadiusQuadraticCoordinateValue (spinBox s) hR M w t.1
        (softRadiusProjectedCoordinate (spinBox s) R M w Z t.1 t.2)) := (soft_radius_finite_second_coordinate_ae hR hd s M w η field hZ).mono
    (fun t ht => congrArg (fun z : ℂ => (softRadiusCenteredBoundary hR Z t.1 A A t.2 : ℂ) * z) ht)
  have right (g : WilsonGeometry) := congrArg
    (fun z : ℂ => ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 : ℝ) : ℂ) * z)
    (soft_radius_quadratic_coordinate_quadrature hR (spinBox s) M w g p probe a)
  refine ⟨result.1.congr eq.symm, result.2.1.congr (.of_forall right), ?_⟩
  calc
    _ = _ := congrArg (fun z : ℂ => (softRadiusEnergy R p : ℂ) ^ 2 * z) (integral_congr_ae eq)
    _ = _ := result.2.2
    _ = _ := integral_congr_ae (.of_forall right)

end UV.WilsonSoft
