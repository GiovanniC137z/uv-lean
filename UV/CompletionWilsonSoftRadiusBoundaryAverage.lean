import UV.CompletionWilsonSoftRadiusAverage
import UV.WilsonPhotonBoundaryWord

/-! Actual boundary observables in the physical-radius source average.

The external Fourier quadratures use the same common Gaussian sample
as the visited field and its one complementary copy. Their finite
products have all required moments. Every fixed electric derivative
and carrier limit is therefore transported under this literal joint
boundary/visit expectation. The auxiliary copy introduces no new
charged field and does not change its measured source.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology ENNReal
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume
abbrev SoftRadiusBoundarySample := PreparedSample × PhotonSample

theorem soft_radius_joint_interval_measurable (R : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (j : Fin 4) (b : Bool) :
    Measurable (fun q : SoftRadiusBoundarySample × Torus =>
      softRadiusPreparedInterval R Z q.1.1 j b q.2) :=
  (soft_radius_prepared_interval_measurable R hZ j b).comp
    (measurable_fst.fst.prodMk measurable_snd)

theorem soft_radius_joint_spatial_moments {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2)) :
    let μ := ((normalizedReturn d).prod η).prod ν
    ∀ j b (n : ℕ), MemLp (fun q : SoftRadiusBoundarySample × Torus =>
      |softRadiusPreparedInterval R Z q.1.1 j b q.2| ^ n) 2 ((μ.prod ν).prod Mtorus) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro μ j b n
  have project : MeasurePreserving
      (fun q : SoftRadiusBoundarySample × Torus => (q.1.1, q.2))
      ((μ.prod ν).prod Mtorus) (μ.prod Mtorus) :=
    ((MeasurePreserving.id μ).prod (measurePreserving_snd (μ := ν) (ν := Mtorus))).comp
      (measurePreserving_prodAssoc μ ν Mtorus)
  have m := (soft_radius_prepared_spatial_moments hR hd η field hZ).1 j b n
  exact m.comp_measurePreserving (f := fun q : SoftRadiusBoundarySample × Torus => (q.1.1, q.2)) project

theorem soft_radius_auxiliary_copy_source {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (e : ℝ) (y : SoftRadiusBoundarySample) :
    softRadiusRandomWeight (X := fun y : SoftRadiusBoundarySample => softRadiusPreparedInterval R Z y.1) hR M w (fun a j => (a.1.1.2 j : ℝ))
      (soft_radius_joint_interval_measurable R hZ) e y =
        softRadiusPreparedWeight hR M w hZ e y.1 := by
  rfl

/-- The external boundary word is integrated on the actual joint
law. All fixed electric orders commute with that expectation and
with removal of the ordinary full-spin carrier cutoff. -/
theorem soft_radius_boundary_average_orders {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    {ι : Type} [Fintype ι] (p : ι → TorusMode) (hp : ∀ i, p i ≠ 0)
    (j : ι → Fin 4) (c : ι → ℂ) :
    let μ := ((normalizedReturn d).prod η).prod ν
    let B := boundaryWord (fun i => softRadiusEnergy R (p i))
      (fun i => softRadiusBoundaryTest R (p i) (j i) (c i))
    let N := fun e (y : SoftRadiusBoundarySample) => softRadiusPreparedWeight hR M w hZ e y.1
    let cut := fun s e (y : SoftRadiusBoundarySample) =>
      softRadiusSampleWeight s R M w (fun a => (y.1.1.2 a : ℝ))
        (fun a b x => phaseMark 0 e (softRadiusPreparedInterval R Z y.1 a b x))
    ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, (B y : ℂ) * N e y ∂μ.prod ν) ∧
      (∀ s, ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, (B y : ℂ) * cut s e y ∂μ.prod ν)) ∧
      ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => (B y : ℂ) * iteratedDeriv n (fun v => N v y) e) (μ.prod ν) ∧
        iteratedDeriv n (fun v => ∫ y, (B y : ℂ) * N v y ∂μ.prod ν) e =
          ∫ y, (B y : ℂ) * iteratedDeriv n (fun v => N v y) e ∂μ.prod ν ∧
        Tendsto (fun s => iteratedDeriv n (fun v => ∫ y, (B y : ℂ) * cut s v y ∂μ.prod ν) e)
          atTop (𝓝 (iteratedDeriv n (fun v => ∫ y, (B y : ℂ) * N v y ∂μ.prod ν) e)) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro μ B N cut
  let oldZ := fun (t : IntervalSlot) (z : PhotonSample) => z (photonFeature t)
  have oldField : IsIntervalField ν oldZ := ⟨field.1, fun _ => Filter.EventuallyEq.rfl⟩
  have energy (i : ι) : 0 < softRadiusEnergy R (p i) :=
    div_pos (mode_energy_pos (hp i)) (sq_pos_of_pos (zero_lt_one.trans_le hR))
  have mom := boundary_word_moments oldField ((normalizedReturn d).prod η)
    (fun i => softRadiusEnergy R (p i)) energy
    (fun i => softRadiusBoundaryTest R (p i) (j i) (c i))
  have result := soft_radius_averaged_sample_orders (μ := μ.prod ν)
    (X := fun y : SoftRadiusBoundarySample => softRadiusPreparedInterval R Z y.1) hR M hw
    (fun (y : SoftRadiusBoundarySample) a => (y.1.1.2 a : ℝ))
    (fun a => measurable_subtype_coe.comp
      ((measurable_pi_apply a).comp measurable_fst.fst.snd))
    (fun y a => (y.1.1.2 a).2) (soft_radius_joint_interval_measurable R hZ)
    (soft_radius_joint_spatial_moments hR hd η field hZ)
    (fun y => (B y : ℂ)) mom.1.ofReal
  simpa only [soft_radius_auxiliary_copy_source] using result

end UV.WilsonSoft
