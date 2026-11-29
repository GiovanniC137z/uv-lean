import UV.ContinueTwoBandFourierPolygonLifts

/-! The finite-slab determinant coefficient, written entirely in the
signed one-sided ordered-hop densities and actual temporal/spatial Wilson
transports. The temporal diagonals have zero carrier measure. -/

noncomputable section
open MeasureTheory Set

namespace UV.SectorPlane

private theorem slab_time_avoids (T a b c t : ℝ) :
    ∀ᵐ x ∂twoBandSlabMeasure T a b c, x.1 ≠ t := by
  apply ae_restrict_of_ae
  exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure Spatial))).ae (p := fun u => u ≠ t)
    (show ∀ᵐ x : ℝ, x ≠ t from compl_mem_ae_iff.mpr (measure_singleton t))

theorem twoBand_polygon_times_distinct {n : ℕ} (T a b c : ℝ) (i j : Fin (n+1)) (hij : i ≠ j) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin (n+1) => twoBandSlabMeasure T a b c), (v i).1 ≠ (v j).1 := by
  let μ := twoBandSlabMeasure T a b c
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (twoBandSlabMeasure T a b c))
  letI : SigmaFinite (Measure.pi (fun _ : Fin n => μ)) := Measure.pi.sigmaFinite (fun _ : Fin n => μ)
  letI : SFinite (Measure.pi (fun _ : Fin n => μ)) := by infer_instance
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have h : ∀ᵐ p : TwoBandPoint × (Fin n → TwoBandPoint) ∂(μ.prod (Measure.pi (fun _ => μ))),
      p.1.1 ≠ (p.2 k).1 := by
    have he : MeasurableSet {p : TwoBandPoint × (Fin n → TwoBandPoint) | p.1.1 ≠ (p.2 k).1} :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))).compl
    apply (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := Measure.pi (fun _ : Fin n => μ)) he).mpr
    apply ae_of_all; intro x
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) k).ae (p := fun y => x.1 ≠ y.1)
      ((slab_time_avoids T a b c x.1).mono fun _ h => h.symm)
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).quasiMeasurePreserving.ae (p := fun p => p.1.1 ≠ (p.2 k).1) h

private theorem vertex_ne_next (n : ℕ) (i : Fin (2*n+2)) : i ≠ finRotate _ i := by
  by_cases h : i = Fin.last (2*n+1)
  · subst i
    rw [finRotate_last]
    exact Fin.ne_of_gt (by simp [Fin.lt_iff_val_lt_val])
  · exact ((lt_finRotate_iff_ne_last i).mpr h).ne

def twoBandOrientedPolygon (n : ℕ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ) (φ : TwoBandPoint → ℝ)
    (m q g σ a b c : ℝ) (w : Fin (2*n+2) → TwoBandWinding) (v : Fin (2*n+2) → TwoBandPoint) : ℂ :=
  ∏ j : Fin (2*n+2),
    let s := if j.val%2=0 then false else true
    let x := v j
    let y := v (finRotate _ j)
    (g * orderedHopOrientedWeight m σ s (twoBandLiftedStep a b c (w j) x y) : ℝ) *
      twoBandLiftedPhase s A φ q a b c (w j) x y

theorem twoBand_slab_signed_ordered_paths (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ a b c : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    let μ := Measure.pi (fun _ : Fin (2*n+2) => twoBandSlabMeasure T a b c)
    let F := twoBandOrientedPolygon n A φ m q g σ a b c
    Summable (fun w => ∫ v, ‖F w v‖ ∂μ) ∧ HasSum (fun w => ∫ v, F w v ∂μ)
      (twoBandSlabClosedCycle T hA hφ hm q g hσ ha hb hc n) := by
  intro μ F
  let K := fun (w : Fin (2*n+2) → TwoBandWinding) (v : Fin (2*n+2) → TwoBandPoint) =>
    ∏ j : Fin (2*n+2), twoBandSlabWindingHop (if j.val%2=0 then false else true) A φ m q g σ a b c (w j) (v j) (v (finRotate _ j))
  have hcell : ∀ᵐ v ∂μ, ∀ i, (v i).2 ∈ twoBandTorusCell a b c := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (2*n+2) => twoBandSlabMeasure T a b c) i).ae (p := fun x => x.2 ∈ twoBandTorusCell a b c) (twoBand_slab_cell_ae T a b c)
  have ht : ∀ᵐ v ∂μ, ∀ i, (v i).1 ≠ (v (finRotate _ i)).1 := ae_all_iff.mpr fun i =>
    twoBand_polygon_times_distinct _ _ _ _ _ _ (vertex_ne_next n i)
  have he (w) : K w =ᵐ[μ] F w := by
    filter_upwards [hcell,ht] with v hv ht'
    apply Finset.prod_congr rfl; intro j _
    exact twoBand_winding_step_weight _ _ _ _ _ _ _ _ _ _ _ _ _ (hv j) (hv _) (ht' j)
  obtain ⟨hN,hS⟩ := twoBand_polygon_winding_sum T hA hφ hm q g hσ ha hb hc n
  exact ⟨hN.congr (fun w => integral_congr_ae ((he w).mono fun _ h => congrArg norm h)),hS.congr_fun fun w => integral_congr_ae (he w).symm⟩

end UV.SectorPlane
