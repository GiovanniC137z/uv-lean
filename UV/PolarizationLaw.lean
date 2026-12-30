import UV.PolarizationJoint

noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩




theorem response_m {Y : Type*} [MeasurableSpace Y] (σ : Y → ℝ) (hs : Measurable σ)
    (hp : ∀ y,0<σ y) (u : Y → ConeUnitDirection) (hu : Measurable u)
    {m : ℝ} (hm : 0<m) (e : ℝ) (p : OSFourSpace) :
    Measurable (fun y => measured m (σ y) e p (u y)) := by
  have pr (c : ℝ) : Continuous (fun k => propagator m 0 (k+c • p)) := by
    simp_rw [relative_chord_free_leg hm]
    have hn (k : OSFourSpace) : freeDiracNumerator m k= -compressedCliffordVertex k+(m:ℂ) • 1 := by
      simp [freeDiracNumerator,compressedCliffordVertex,neg_smul]
    unfold freeDiracPropagator
    simp_rw [hn]
    apply Continuous.smul
    · apply Continuous.inv₀ (by fun_prop)
      intro x; exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact (compressedCliffordVertex.continuous.comp
        (continuous_id.add continuous_const)).neg.add continuous_const
  have b {n : ℕ} (c : ℝ) (a : Fin (n+1) → ℝ) :
      Measurable (fun z : Y × OSFourSpace =>
        (transferVertex (u z.1) c a p).blockAtWidths m 0 (σ z.1) z.2) :=
    ((pr c).measurable.comp measurable_snd).mul
      (sampledContact _ (hs.comp measurable_fst) (fun y => hp y.1) _ (hu.comp measurable_fst)
        _ measurable_snd c a p)
  have tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable
  have f : Measurable (fun z : Y × OSFourSpace => relativePolarization m (σ z.1) e (u z.1) p z.2) :=
    measurable_const.mul (Complex.continuous_re.measurable.comp
      ((tr.comp (b 0 ![1,-1])).sub (tr.comp ((b 0 ![1]).mul (b 1 ![-1])))))
  exact f.stronglyMeasurable.integral_prod_right'.measurable

end UV.RelativeSoft
