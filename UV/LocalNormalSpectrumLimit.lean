import UV.LocalNormalSpectrumScalar

/-! A monotone limit of nonnegative exponential moments with a finite numerical limit gives both integrability and the exact integral. This avoids using the default value of a nonintegrable integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

theorem monotone_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {F : Ω → ℝ} {u : ℕ → ℝ} {z : ℝ}
    (f0 : ∀ n x, 0 ≤ f n x) (F0 : ∀ x, 0 ≤ F x) (me : Measurable F)
    (incr : ∀ x, Monotone fun n => f n x)
    (a : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (e : ∀ n, (∫ x, f n x ∂μ) = exp (u n)) (c : Tendsto u atTop (𝓝 z)) :
    Integrable F μ ∧ (∫ x, F x ∂μ) = exp z := by
  have i (n : ℕ) : Integrable (f n) μ := by
    by_contra hn
    exact Real.exp_ne_zero _ ((e n).symm.trans (integral_undef hn))
  have l : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (F x) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (i n).aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (incr x h))
      (a.mono fun _ hx => ENNReal.tendsto_ofReal hx)
  have r : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) = ENNReal.ofReal (exp z) := by
    refine tendsto_nhds_unique l ((ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp c)).congr
      (fun n => ?_))
    change ENNReal.ofReal (exp (u n)) = _
    rw [←e n,ofReal_integral_eq_lintegral_ofReal (i n) (.of_forall (f0 n))]
  have g := ae_of_all μ F0
  have k : Integrable F μ := ⟨me.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal g).mpr (r.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨k,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg F0) (exp_pos z).le).mp
    ((ofReal_integral_eq_lintegral_ofReal k g).trans r)⟩

end UV.LocalNormal.Spectrum
