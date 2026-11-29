import UV.ContinueOrderedHopPlacementBudget

/-! Real interpolation coordinates for every labelled source end. The unit
square has mass one, so the hard branch and the scalar branch can share the
same product measure. -/

noncomputable section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

def hoppingIntervalMeasure : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure hoppingIntervalMeasure :=
  ⟨by rw [hoppingIntervalMeasure,Measure.restrict_apply_univ,Real.volume_Icc]; norm_num⟩
def hoppingSquare := hoppingIntervalMeasure.prod hoppingIntervalMeasure
instance : IsProbabilityMeasure hoppingSquare := by unfold hoppingSquare; infer_instance

theorem square_integrable {f : ℝ × ℝ → ℂ} (hf : Continuous f) : Integrable f hoppingSquare := by
  rw [hoppingSquare,hoppingIntervalMeasure,Measure.prod_restrict,←Measure.volume_eq_prod]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem square_integral {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    (∫ z, f z ∂hoppingSquare) = ∫ s in (0:ℝ)..1, ∫ θ in (0:ℝ)..1, f (s,θ) := by
  rw [hoppingSquare,integral_prod _ (square_integrable hf)]
  simp only [hoppingIntervalMeasure,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

/-- The finite choices record the original prefix slot and the temporal or
spatial extra derivative. On a hard end, the single distinguished choice
carries the nonzero ordinary term. -/
abbrev EndpointChoice {N : ℕ} (j : Fin N) := Fin (j.val+1) × Bool

def ElectricMark.placedTerm {N : ℕ} (m : ElectricMark) (j : Fin N) (c : EndpointChoice j)
    (r : ℝ × ℝ) : HoppingPlacement N :=
  if m.routingRadius ≤ 1 then
    match m.polarization with
    | .density => softScalarTerm j c.1 c.2 m.frequency m.momentum r.2
    | .spatial e => softTransverseTerm j c.1 c.2 m.frequency m.momentum e r.1 r.2
  else if c=(0,true) then ordinaryTerm j m else (ordinaryTerm j m).scale 0

@[fun_prop] private theorem continuous_segment_arg {X : Type*} [TopologicalSpace X] (s : X → ℝ)
    (hs : Continuous s) {k : ℕ} (i : Fin (k+1)) : Continuous (fun x => segmentWeight (s x) i) := by
  unfold segmentWeight; split <;> first | exact continuous_const | exact hs

private theorem interpolated_eval_cont {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (b : Bool)
    (η μ ν : ℝ) (p : Spatial) (v : UnitVector Spatial) (z : Fin N → OrderedHopStep)
    {X : Type*} [TopologicalSpace X] {s θ : X → ℝ} (hs : Continuous s) (ht : Continuous θ) :
    Continuous (fun x => (differenceTerm j i b (s x) (θ x) η μ ν p v).eval z) := by
  cases b <;> simp only [differenceTerm,interpolatedDerivative,interpolatedPhases,eval_combine,eval_scale,
    eval_atSlot,eval_prefix,if_true,Bool.false_eq_true,if_false,HoppingSlotInsertion.factor,
    openingFourierWave,twoBandDisplacementWave] <;> fun_prop

theorem ElectricMark.continuous_placed {N : ℕ} (m : ElectricMark) (j : Fin N) (c : EndpointChoice j)
    (z : Fin N → OrderedHopStep) : Continuous (fun r : ℝ × ℝ => (m.placedTerm j c r).eval z) := by
  unfold placedTerm
  split
  · rcases m with ⟨ν,p,_|e⟩
    · simp only [softScalarTerm,eval_combine]
      exact (interpolated_eval_cont (X := ℝ × ℝ) j c.1 c.2 _ _ _ _ _ z continuous_const continuous_snd).mul continuous_const
    · simp only [softTransverseTerm,eval_combine]
      exact (interpolated_eval_cont (X := ℝ × ℝ) j c.1 c.2 _ _ _ _ _ z continuous_fst continuous_snd).mul continuous_const
  · exact continuous_const

private theorem sum_bool_pair {k : ℕ} (f : Fin k × Bool → ℂ) :
    ∑ j, f j = ∑ i, (f (i,true) + f (i,false)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

theorem ElectricMark.representative_square {N : ℕ} (m : ElectricMark) (j : Fin N) (z : Fin N → OrderedHopStep) :
    m.routedRepresentative j z = ∫ r, ∑ c : EndpointChoice j, (m.placedTerm j c r).eval z ∂hoppingSquare := by
  rw [square_integral (continuous_finset_sum _ fun c _ => m.continuous_placed j c z)]
  unfold routedRepresentative placedTerm
  dsimp only
  split
  · rcases m with ⟨ν,p,_|e⟩
    · simp only [sum_bool_pair]
      simp
    · simp only [sum_bool_pair]
  · have he : (∑ c : EndpointChoice j, (if c=(0,true) then ordinaryTerm j m else
        (ordinaryTerm j m).scale 0).eval z) = (ordinaryTerm j m).eval z := by
      have hi (c : EndpointChoice j) : (if c=(0,true) then ordinaryTerm j m else
          (ordinaryTerm j m).scale 0).eval z = if c=(0,true) then (ordinaryTerm j m).eval z else 0 := by
        split <;> simp [eval_scale]
      simp_rw [hi]
      simp
    simp only [he]
    simp

theorem ElectricMark.placed_budget {N : ℕ} (m : ElectricMark) (j : Fin N) (c : EndpointChoice j)
    (r : ℝ × ℝ) (hs : r.1 ∈ Icc (0:ℝ) 1) :
    (m.placedTerm j c r).grade ≤ 2 ∧ ‖(m.placedTerm j c r).coefficient‖ ≤ 1 := by
  unfold placedTerm
  split
  · rcases m with ⟨ν,p,_|e⟩
    · exact ⟨(soft_scalar_grade ..).le,soft_scalar_coefficient ..⟩
    · exact ⟨(soft_transverse_grade ..).le,soft_transverse_coefficient _ _ _ _ _ _ hs _⟩
  · split
    · exact ⟨(ordinary_grade ..).le.trans (by decide), (ordinary_coefficient ..).le⟩
    · rw [grade_scale]
      exact ⟨(ordinary_grade ..).le.trans (by decide),by simp [scale]⟩

end UV.SectorPlane.OrderedTwoBandPath
