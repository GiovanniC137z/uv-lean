import UV.LockedCarrierProducts

/-! Common-character products with the physical axial running signs.
The criterion is at positive height. No boundary multiplication of
distributions, independent switching of individual lines or extension
at zero axial momentum is used. -/
noncomputable section
open UV.Carrier
namespace UV.SectorPlane

theorem Plane.line_directed {E : Type*} [NormedAddCommGroup E] (diamond : Plane E)
    (ε : Evolution) (h : Height) (φ : ℂ → ℂ) (a m k₀ : ℝ) (k : Spatial) (hk : k₀ ≠ 0) :
    let L := diamond.scalarLine ε h φ a m k₀ k hk
    L = directed (quotientCharacterEquiv L).1 := by
  intro L
  unfold L Plane.scalarLine
  rw [diamond.pole_inverse_complex,←directed_mul,←directed_mul]
  simp [directed]

theorem Plane.line_product_criterion {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (diamond : Plane E) (ε : Evolution) (s : Finset ι) (h : ι → Height)
    (φ : ι → ℂ → ℂ) (a m k₀ : ι → ℝ) (k : ι → Spatial) (hk : ∀ i, k₀ i ≠ 0) (c : ℂ) :
    let L := fun i => diamond.scalarLine ε (h i) (φ i) (a i) (m i) (k₀ i) (k i) (hk i)
    let p := ∏ i ∈ s, (quotientCharacterEquiv (L i)).1
    (∀ i, ‖diamond.epsilonVector (h i)‖ = (h i : ℝ) ∧
      (diamond.runningUnit (k₀ i) (hk i) : E) =
        ‖k₀ i • (diamond.poleUnit:E)‖⁻¹ • (k₀ i • (diamond.poleUnit:E))) ∧
    (algebraMap ℂ QuotientCarrier c * (∏ i ∈ s, L i) = directed (c*p) ↔ p = 0 ∨ c.im = 0) := by
  intro L p
  refine ⟨fun i => ⟨diamond.epsilonVector_norm _,diamond.running_unit_from_aligned (hk i)⟩,?_⟩
  have he : (∏ i ∈ s, L i) = ∏ i ∈ s, directed (quotientCharacterEquiv (L i)).1 :=
    Finset.prod_congr rfl fun i _ => diamond.line_directed _ _ _ _ _ _ _ _
  rw [he]
  exact phase_criterion s (fun i => (quotientCharacterEquiv (L i)).1) c

theorem comparison_adjoint (p n : ℂ) :
    quotientCharacterEquiv.symm
      (coefficientAdjoint (quotientCharacterEquiv (p • projectorPlus + n • projectorMinus))) =
      star p • projectorPlus + star n • projectorMinus := by
  apply quotientCharacterEquiv.injective
  simp [projectorPlus,projectorMinus,coefficientAdjoint]

theorem projected_function (F : ℂ → ℂ) (A : QuotientCarrier) :
    quotientCharacterEquiv.symm (carrierFunction F (quotientCharacterEquiv A)) =
      F (quotientCharacterEquiv A).1 • projectorPlus +
      F (quotientCharacterEquiv A).2 • projectorMinus := by
  apply quotientCharacterEquiv.injective
  simp [projectorPlus,projectorMinus,carrierFunction]
end UV.SectorPlane
