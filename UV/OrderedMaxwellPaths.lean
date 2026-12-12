import UV.OrderedMaxwellAssembly

/-! Exponentiate the continuum matter logarithm. The factorial for the
labelled charged paths comes from the exponential and is independent
of the internal photon factorial and of the marks. -/

noncomputable section
open MeasureTheory Finset UV.SectorPlane
open scoped Classical
namespace UV.OrderedMaxwell
open OrderedTwoBandPath

private theorem count_integral {V : Type} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {f : V → ℂ} (hf : Integrable f Measure.count) :
    ∫ x, f x ∂Measure.count = ∑' x, f x := by
  rw [integral_countable' hf]
  simp [measureReal_def]

def logIntegrand (S : MatterSeries) (q : ℝ) (B : RealConnection) (n : ℕ) (d : Fin n → OrderedHopStep) :=
  orderedHopLogWord S.m S.σ S.g (backgroundPhases q (S.φ n) B) d

def independent (S : MatterSeries) (q : ℝ) (B : RealConnection) (n : ℕ) :=
  ∑' N : OrderedGraphVertices n → ℕ, ∫ d : OrderedGraphHops N,
    ∏ v, logIntegrand S q B (N v) (d v)

theorem independent_power (S : MatterSeries) (q : ℝ) (B : RealConnection) (n : ℕ) :
    independent S q B n = S.logarithm q B ^ (n+1) := by
  let V := OrderedGraphVertices n
  let f := fun k => ∫ d, logIntegrand S q B k d
  have hs : Summable (fun k => ∫ d, ‖logIntegrand S q B k d‖) := by
    simpa only [logIntegrand,List.length_nil,pow_zero,List.map_nil,List.prod_nil,one_mul]
      using (S.marked_logarithm_absolute q (le_refl (0:ℝ)) [] B).2
  have hi : Integrable f Measure.count :=
    integrable_count_iff.mpr (hs.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _))
  have he : Measure.pi (fun _ : V => (Measure.count : Measure ℕ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    rw [←Set.univ_pi_singleton x,Measure.pi_pi,Set.univ_pi_singleton]
    simp
  have hh := Integrable.fintype_prod (fun _ : V => hi)
  rw [he] at hh
  have h := integral_fintype_prod_eq_prod (μ := fun _ : V => (Measure.count : Measure ℕ)) (fun _ => f)
  rw [he,count_integral hh,count_integral hi,prod_const,card_univ] at h
  have hc : Fintype.card V = n+1 := by simp [V,OrderedGraphVertices]
  rw [hc] at h
  exact (tsum_congr (fun N : V → ℕ =>
    integral_fintype_prod_volume_eq_prod (fun v : V => logIntegrand S q B (N v)))).trans h

theorem path_exponential (S : MatterSeries) (q : ℝ) (B : RealConnection) :
    Complex.exp (S.logarithm q B) =
      1 + ∑' n, independent S q B n / ((n+1).factorial:ℂ) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ℂ (S.logarithm q B)
  rw [Complex.exp_eq_exp_ℂ,←h.tsum_eq,h.summable.tsum_eq_zero_add]
  simp only [independent_power,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]

end UV.OrderedMaxwell
