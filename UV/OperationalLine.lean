import UV.OperationalShell
import UV.OperationalModes

/-! An operational cut consumes the full tagged oriented line. Equal scalar values on particular rays do not identify labels, arrows or physical cut maps. This construction makes no discontinuity assertion. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



structure OrientedLine (d : Plane E) where
  side : Evolution
  profile : ℂ → ℂ
  depth : ℝ
  mass : ℝ

variable {d : Plane E} (L : OrientedLine d)

def OrientedLine.virtual (h : Height) (q : MassiveMomentum) (hq : q.1 ≠ 0) :=
  d.scalarLine L.side h L.profile L.depth L.mass q.1 q.2 hq

def OrientedLine.cut (f g : MassiveMomentum → F) (h : ℝ) :=
  complexSelector (d.eta L.side) L.mass h (fun q => inner ℂ (f q) (g q))

def OrientedLine.measure := d.cutMeasure L.side L.mass

omit [CompleteSpace F] in
theorem OrientedLine.replace_all (ε : Evolution) (m a b : ℝ)
    (φ ψ : ℂ → ℂ) (f g : MassiveMomentum → F) :
    (OrientedLine.mk (d:=d) ε φ a m).cut f g =
      (OrientedLine.mk (d:=d) ε ψ b m).cut f g := rfl

theorem OrientedLine.explicit_virtual (f : RawProbe) (h : Height)
    (q : MassiveMomentum) (hq : q.1 ≠ 0) :
    directed (f q) * L.virtual h q hq =
      directed (d.linePhase L.side *
        (runningAxialTest f q * d.rawWeight L.side L.profile L.depth L.mass h q)) := by
  rw [virtual,Plane.scalarLine,d.pole_inverse_complex]
  simp only [←directed_mul,Plane.linePhase,Plane.rawWeight,d.pole_coefficient_eq_inv,
    Plane.scalarKernelReadout,Plane.shiftedShellCoefficient,massiveD,runningAxialTest,Complex.ofReal_mul]
  congr 1
  ring

omit [CompleteSpace F] in
theorem OrientedLine.selected_limit {f g : MassiveMomentum → F}
    (hf : Continuous f) (hg : Continuous g) (hs : HasCompactSupport f) :
    Tendsto (L.cut f g) (𝓝[>] 0) (𝓝 (∫ k, inner ℂ (f k) (g k) ∂L.measure)) := by
  refine d.complex_selector_limit L.side L.mass (hf.inner hg) ?_
  refine HasCompactSupport.of_support_subset_isCompact hs ?_
  intro x hx
  refine subset_tsupport f ?_
  change f x ≠ 0
  intro h
  exact hx (by simp [h])

variable {ι : Type*} [Countable ι]

theorem OrientedLine.positive_resolution
    (b : MassiveMomentum → HilbertBasis ι ℂ F)
    (hb : ∀ i, AEStronglyMeasurable (fun q => b q i) L.measure)
    {f g : MassiveMomentum → F}
    (hf : Continuous f) (hg : Continuous g)
    (hs : HasCompactSupport f) (ht : HasCompactSupport g) :
    ∃ z : ℂ, Tendsto (L.cut f g) (𝓝[>] 0) (𝓝 z) ∧
      HasSum (fun i => ∫ k, modePair b f g i k ∂L.measure) z ∧
      z=∫ p, inner ℂ (f (cutArrow L.side p)) (g (cutArrow L.side p)) ∂d.positiveShellMeasure L.mass := by
  letI : IsFiniteMeasureOnCompacts L.measure := d.cut_locally_finite _ _
  exact ⟨_,L.selected_limit hf hg hs,
    physical_mode_sum b hb (hf.memLp_of_hasCompactSupport hs) (hg.memLp_of_hasCompactSupport ht),
    integral_map (cut_arrow_continuous L.side).measurable.aemeasurable
      (hf.inner (𝕜:=ℂ) hg).aestronglyMeasurable⟩

end UV.SectorPlane
