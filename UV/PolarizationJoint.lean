import UV.PolarizationAverage

noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩


theorem sampled {Y : Type*} [MeasurableSpace Y] (σ : Y → ℝ) (hs : Measurable σ)
    (hp : ∀ y,0<σ y) (u : Y → ConeUnitDirection) (hu : Measurable u)
    (k : Y → OSFourSpace) (hk : Measurable k) (n : ℕ) :
    Measurable (fun y => mark (σ y) (fun _ : Fin n => lockedUnit (u y)) (k y)) := by
  let F := fun v : OSFourSpace => fun x : OSFourSpace =>
    iteratedFDeriv ℝ n unitKinetic x (fun _ => v)
  have m : Measurable (Function.uncurry F) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      exact (iteratedFDeriv ℝ n unitKinetic x).cont.comp
        (continuous_pi fun _ => continuous_id)
    intro v
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => OSFourSpace) DiracMatrix
      (fun _ => v)).continuous.comp
        (unitKinetic.smooth n).continuous_iteratedFDeriv').measurable
  have hv : Measurable (fun y => (lockedUnit (u y)).val) :=
    heatSectorCoordinates.continuous.measurable.comp (measurable_subtype_coe.comp hu)
  rw [show (fun y => mark (σ y) (fun _ : Fin n => lockedUnit (u y)) (k y)) =
    (fun y => ((σ y)⁻¹ * (σ y)^n) • F (lockedUnit (u y)).val (σ y • k y)) from
      funext (fun y => mark_scaled (hp y) (fun _ : Fin n => lockedUnit (u y)) (k y))]
  exact (hs.inv.mul (hs.pow_const n)).smul (m.comp (hv.prodMk (hs.smul hk)))

theorem sampledContact {Y : Type*} [MeasurableSpace Y] (σ : Y → ℝ) (hs : Measurable σ)
    (hp : ∀ y,0<σ y) (u : Y → ConeUnitDirection) (hu : Measurable u)
    (k : Y → OSFourSpace) (hk : Measurable k) {n : ℕ} (c : ℝ)
    (a : Fin (n+1) → ℝ) (p : OSFourSpace) :
    Measurable (fun y => (transferVertex (u y) c a p).contact (σ y) (k y)) := by
  let h := sampled _ (hs.comp (measurable_fst (β:=Fin (n+1) → ℝ)))
    (fun y => hp y.1) _ (hu.comp measurable_fst) _ ((hk.comp measurable_fst).add
      ((chordShift_measurable (c • p) (fun i => a i • p)).comp measurable_snd)) (n+1)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end UV.RelativeSoft
