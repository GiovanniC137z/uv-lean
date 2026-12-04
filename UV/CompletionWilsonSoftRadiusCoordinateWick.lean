import UV.CompletionWilsonSoftRadiusProjectionPairing

/-! Wick contractions of the actual finite trace/matrix coordinates.

The finite link sums are retained in every coordinate. The first
and second coordinate kernels are the literal physical Fourier
kernels, and their history bounds were proved from the actual
spin matrices and displaced trace. The coefficient multiplying
a coordinate may depend measurably on the same history.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
abbrev SoftWilsonLink := Fin 4 × Bool

def softRadiusCoordinateKernel (s : Finset Slot) (R M w : ℝ)
    (i : SoftFiniteCoordinate s) (n : ℕ) (l : SoftWilsonLink)
    (g : WilsonGeometry) (x : Torus) : ℝ :=
  softRadiusSpatialCoordinateWeight s R M w (fun j => (g.2 j : ℝ)) i n l.1 l.2 x

def softRadiusProjectedCoordinate (s : Finset Slot) (R M w : ℝ)
    (Z : IntervalSlot → PhotonSample → ℝ) (g : WilsonGeometry)
    (z : PhotonSample × PhotonSample) (n : ℕ) (i : SoftFiniteCoordinate s) : ℝ :=
  ∑ l : SoftWilsonLink, softRadiusProjectedMark R Z g z l.1 l.2 n
    (softRadiusCoordinateKernel s R M w i n l g)

def softRadiusQuadratureCoordinate (s : Finset Slot) (R M w : ℝ)
    (g : WilsonGeometry) (p : TorusMode) (probe : Fin 4) (a : ℂ)
    (n : ℕ) (i : SoftFiniteCoordinate s) : ℝ :=
  ∑ l : SoftWilsonLink, softRadiusProjectedQuadrature g p probe a l.1 l.2 n
    (softRadiusCoordinateKernel s R M w i n l g)

theorem soft_radius_coordinate_kernel_control {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (i : SoftFiniteCoordinate s) (n : ℕ) (l : SoftWilsonLink) :
    Measurable (Function.uncurry (softRadiusCoordinateKernel s R M w i n l)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g x, ‖softRadiusCoordinateKernel s R M w i n l g x‖ ≤ C := by
  have meas := soft_radius_spatial_coordinate_measurable s R M w
    (fun q : WilsonGeometry × Torus => fun j => (q.1.2 j : ℝ))
    (fun j => measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd))
    Prod.snd measurable_snd i n l.1 l.2
  obtain ⟨C, hC, bound⟩ := soft_radius_spatial_coordinate_bound hR s M hw i n l.1 l.2
  exact ⟨meas, C, hC, fun g x => bound _ (fun j => (g.2 j).2) x⟩

section CommonPreparation

variable {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
variable (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
variable (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
variable {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
variable {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
variable (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))

include hd hw field hZ

theorem soft_radius_coordinate_amputated_pair {p : TorusMode} (hp : p ≠ 0)
    (probe : Fin 4) (hpj : p probe = 0) (a : ℂ) (i j : SoftFiniteCoordinate s)
    (B : WilsonGeometry → ℂ) (mB : Measurable B)
    {C : ℝ} (hC : 0 ≤ C) (cap : ∀ g, ‖B g‖ ≤ C) :
    let ρ := (normalizedReturn d).prod η
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    let F := fun t : WilsonGeometry × PhotonSample × PhotonSample => B t.1 *
      ((softRadiusCenteredBoundary hR Z t.1 A A t.2 *
        (softRadiusProjectedCoordinate s R M w Z t.1 t.2 1 i *
          softRadiusProjectedCoordinate s R M w Z t.1 t.2 1 j) : ℝ) : ℂ)
    let G := fun g => B g * ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
      (softRadiusQuadratureCoordinate s R M w g p probe a 1 i *
        softRadiusQuadratureCoordinate s R M w g p probe a 1 j) : ℝ) : ℂ)
    Integrable F (ρ.prod (ν.prod ν)) ∧ Integrable G ρ ∧
      (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F t ∂ρ.prod (ν.prod ν)) = ∫ g, G g ∂ρ := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro ρ A F G
  let U := softRadiusCoordinateKernel s R M w i 1
  let V := softRadiusCoordinateKernel s R M w j 1
  let F₀ := fun (l m : SoftWilsonLink) (t : WilsonGeometry × PhotonSample × PhotonSample) => B t.1 *
    ((softRadiusCenteredBoundary hR Z t.1 A A t.2 *
      (softRadiusProjectedMark R Z t.1 t.2 l.1 l.2 1 (U l t.1) *
        softRadiusProjectedMark R Z t.1 t.2 m.1 m.2 1 (V m t.1)) : ℝ) : ℂ)
  let G₀ := fun (l m : SoftWilsonLink) (g : WilsonGeometry) => B g *
    ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
      (softRadiusProjectedQuadrature g p probe a l.1 l.2 1 (U l g) *
        softRadiusProjectedQuadrature g p probe a m.1 m.2 1 (V m g)) : ℝ) : ℂ)
  have per (l m : SoftWilsonLink) :
      Integrable (F₀ l m) (ρ.prod (ν.prod ν)) ∧ Integrable (G₀ l m) ρ ∧
        (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F₀ l m t ∂ρ.prod (ν.prod ν)) = ∫ g, G₀ l m g ∂ρ := by
    obtain ⟨mu, Cu, hu, bu⟩ := soft_radius_coordinate_kernel_control hR s M hw i 1 l
    obtain ⟨mv, Cv, hv, bv⟩ := soft_radius_coordinate_kernel_control hR s M hw j 1 m
    exact soft_radius_projected_amputated_pair hR hd id measurable_id
      (measurePreserving_fst (μ := normalizedReturn d) (ν := η)) field hZ hp probe hpj a
      l.1 m.1 l.2 m.2 (U l) (V m) mu mv hu hv bu bv B mB hC cap
  have fexpand : F = fun t => ∑ l, ∑ m, F₀ l m t := by
    funext t
    simp only [F, F₀, softRadiusProjectedCoordinate, U, V, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have gexpand : G = fun g => ∑ l, ∑ m, G₀ l m g := by
    funext g
    simp only [G, G₀, softRadiusQuadratureCoordinate, U, V, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have fi (l) : Integrable (fun t => ∑ m, F₀ l m t) (ρ.prod (ν.prod ν)) :=
    integrable_finset_sum _ fun m _ => (per l m).1
  have gi (l) : Integrable (fun g => ∑ m, G₀ l m g) ρ :=
    integrable_finset_sum _ fun m _ => (per l m).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [fexpand]
    exact integrable_finset_sum _ (fun l _ => fi l)
  · rw [gexpand]
    exact integrable_finset_sum _ (fun l _ => gi l)
  rw [fexpand, gexpand, integral_finset_sum _ (fun l _ => fi l),
    integral_finset_sum _ (fun l _ => gi l), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_finset_sum _ (fun m _ => (per l m).1),
    integral_finset_sum _ (fun m _ => (per l m).2.1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => (per l m).2.2

theorem soft_radius_coordinate_amputated_contact {p : TorusMode} (hp : p ≠ 0)
    (probe : Fin 4) (hpj : p probe = 0) (a : ℂ) (i : SoftFiniteCoordinate s)
    (B : WilsonGeometry → ℂ) (mB : Measurable B)
    {C : ℝ} (hC : 0 ≤ C) (cap : ∀ g, ‖B g‖ ≤ C) :
    let ρ := (normalizedReturn d).prod η
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    let F := fun t : WilsonGeometry × PhotonSample × PhotonSample => B t.1 *
      ((softRadiusCenteredBoundary hR Z t.1 A A t.2 *
        softRadiusProjectedCoordinate s R M w Z t.1 t.2 2 i : ℝ) : ℂ)
    let G := fun g => B g * ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
      softRadiusQuadratureCoordinate s R M w g p probe a 2 i : ℝ) : ℂ)
    Integrable F (ρ.prod (ν.prod ν)) ∧ Integrable G ρ ∧
      (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F t ∂ρ.prod (ν.prod ν)) = ∫ g, G g ∂ρ := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro ρ A F G
  let U := softRadiusCoordinateKernel s R M w i 2
  let F₀ := fun (l : SoftWilsonLink) (t : WilsonGeometry × PhotonSample × PhotonSample) => B t.1 *
    ((softRadiusCenteredBoundary hR Z t.1 A A t.2 *
      softRadiusProjectedMark R Z t.1 t.2 l.1 l.2 2 (U l t.1) : ℝ) : ℂ)
  let G₀ := fun (l : SoftWilsonLink) (g : WilsonGeometry) => B g *
    ((2 * wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
      softRadiusProjectedQuadrature g p probe a l.1 l.2 2 (U l g) : ℝ) : ℂ)
  have per (l : SoftWilsonLink) :
      Integrable (F₀ l) (ρ.prod (ν.prod ν)) ∧ Integrable (G₀ l) ρ ∧
        (softRadiusEnergy R p : ℂ) ^ 2 * (∫ t, F₀ l t ∂ρ.prod (ν.prod ν)) = ∫ g, G₀ l g ∂ρ := by
    obtain ⟨mu, Cu, hu, bu⟩ := soft_radius_coordinate_kernel_control hR s M hw i 2 l
    exact soft_radius_projected_amputated_contact hR hd id measurable_id
      (measurePreserving_fst (μ := normalizedReturn d) (ν := η)) field hZ hp probe hpj a
      l.1 l.2 (U l) mu hu bu B mB hC cap
  have fexpand : F = fun t => ∑ l, F₀ l t := by
    funext t
    simp only [F, F₀, softRadiusProjectedCoordinate, U, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum]
  have gexpand : G = fun g => ∑ l, G₀ l g := by
    funext g
    simp only [G, G₀, softRadiusQuadratureCoordinate, U, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [fexpand]
    exact integrable_finset_sum _ (fun l _ => (per l).1)
  · rw [gexpand]
    exact integrable_finset_sum _ (fun l _ => (per l).2.1)
  rw [fexpand, gexpand, integral_finset_sum _ (fun l _ => (per l).1),
    integral_finset_sum _ (fun l _ => (per l).2.1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (per l).2.2

end CommonPreparation

end UV.WilsonSoft
