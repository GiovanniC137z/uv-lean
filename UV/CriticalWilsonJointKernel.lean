import UV.ZeroHeatJets

/-! A dominated limit of bounded kernels on a finite cell converges in the Hilbert–Schmidt norm of the full matrix. The basis need not depend on the approximation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge UV.BoundedHop
variable {X I J : Type} [MeasurableSpace X] [Countable I] {L : Filter J}

open private squareOfBounded from UV.HeatLinkBackgroundFredholm

variable (ρ : Measure X) [IsFiniteMeasure ρ] (d : HilbertBasis I ℂ (Lp ℂ 2 ρ))

theorem distance_sq (K H : SlabKernel.Bounded X) :
    ‖table ρ d K - table ρ d H‖^2 =
    ∫ p : X × X, ‖K.val p.1 p.2 - H.val p.1 p.2‖^2 ∂ρ.prod ρ := by
  let D : SlabKernel.Bounded X := {
    val := fun x y => K.val x y - H.val x y
    measurable := K.measurable.sub H.measurable
    bound := K.bound + H.bound
    nonneg := add_nonneg K.nonneg H.nonneg
    bounded := fun x y => (norm_sub_le ..).trans (add_le_add (K.bounded x y) (H.bounded x y)) }
  have e := table_difference ρ d D K H H 0 (fun x y => by simp [D])
  rw [zero_smul,sub_zero] at e
  rw [←e,table_sq]
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _))).mp
  have hi : Integrable (fun p : X × X => ‖K.val p.1 p.2 - H.val p.1 p.2‖^2) (ρ.prod ρ) :=
    (squareOfBounded ρ D).square
  rw [columns_cost,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [D,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

theorem table_converges [L.IsCountablyGenerated] (K : J → SlabKernel.Bounded X)
    (H : SlabKernel.Bounded X) {C : ℝ} (hb : ∀ i, (K i).bound ≤ C)
    (h : ∀ x y, Tendsto (fun i => (K i).val x y) L (𝓝 (H.val x y))) :
    Tendsto (fun i => table ρ d (K i)) L (𝓝 (table ρ d H)) := by
  have hh : Tendsto (fun i => ‖table ρ d (K i) - table ρ d H‖^2) L (𝓝 0) := by
    simp_rw [distance_sq]
    rw [←integral_zero (μ:=ρ.prod ρ) (G:=ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C + H.bound)^2)
    · exact .of_forall fun i =>
        (((K i).measurable.sub H.measurable).norm.pow_const (2:ℕ)).aestronglyMeasurable
    · refine .of_forall fun i => ae_of_all _ fun p => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
        (add_le_add (((K i).bounded p.1 p.2).trans (hb i)) (H.bounded p.1 p.2))) _
    · exact integrable_const _
    · exact ae_of_all _ fun p => by
        simpa using (((h p.1 p.2).sub_const (H.val p.1 p.2)).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hh.sqrt

end UV.CriticalWilson.Simultaneous
