import UV.ContinueOrderedHopInterpolation

/-! Exact jointly marked source expansion. Each photon end chooses a marking
slot and, at a soft momentum, one prefix slot/type for its extra derivative.
The independent unit-square coordinates retain each endpoint's original
interpolation parameters. -/

noncomputable section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

def combinedTerm {N M : ℕ} (m : Fin M → ElectricMark) (a : Fin M → Fin N)
    (c : (i : Fin M) → EndpointChoice (a i)) (r : Fin M → ℝ × ℝ) : HoppingPlacement N :=
  HoppingPlacement.join (List.ofFn (fun i => (m i).placedTerm (a i) (c i) (r i)))

theorem combined_eval {N M : ℕ} (m : Fin M → ElectricMark) (a : Fin M → Fin N)
    (c : (i : Fin M) → EndpointChoice (a i)) (r : Fin M → ℝ × ℝ) (z : Fin N → OrderedHopStep) :
    (combinedTerm m a c r).eval z = ∏ i, ((m i).placedTerm (a i) (c i) (r i)).eval z := by
  simp only [combinedTerm,eval_join,List.map_ofFn,List.prod_ofFn,Function.comp_def]

theorem combined_budget {N M : ℕ} (m : Fin M → ElectricMark) (a : Fin M → Fin N)
    (c : (i : Fin M) → EndpointChoice (a i)) (r : Fin M → ℝ × ℝ)
    (hs : ∀ i, (r i).1 ∈ Icc (0:ℝ) 1) :
    (combinedTerm m a c r).grade ≤ 2*M ∧ ‖(combinedTerm m a c r).coefficient‖ ≤ 1 := by
  simp only [combinedTerm,grade_join,coefficient_join,List.map_ofFn,List.sum_ofFn,List.prod_ofFn,
    Function.comp_def,norm_prod]
  constructor
  · calc
      _ ≤ ∑ _i : Fin M, 2 := sum_le_sum fun i _ => ((m i).placed_budget (a i) (c i) (r i) (hs i)).1
      _ = 2*M := by simp [mul_comm]
  · exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ((m i).placed_budget (a i) (c i) (r i) (hs i)).2

theorem interpolation_sum {N M : ℕ} (m : Fin M → ElectricMark) (a : Fin M → Fin N)
    (z : Fin N → OrderedHopStep) :
    (∏ i, (m i).routedRepresentative (a i) z) =
      ∑ c : (i : Fin M) → EndpointChoice (a i),
        ∫ r, (combinedTerm m a c r).eval z ∂(Measure.pi (fun _ => hoppingSquare)) := by
  have he (i : Fin M) : (m i).routedRepresentative (a i) z =
      ∑ c : EndpointChoice (a i), ∫ r, ((m i).placedTerm (a i) c r).eval z ∂hoppingSquare := by
    rw [(m i).representative_square,integral_finset_sum]
    intro c _; exact square_integrable ((m i).continuous_placed _ c z)
  simp_rw [he]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply sum_congr rfl
  intro c _
  rw [← integral_fintype_prod_eq_prod (fun i r => ((m i).placedTerm (a i) (c i) r).eval z)]
  apply integral_congr_ae (ae_of_all _ fun r => (combined_eval m a c r z).symm)

/-- Every complete finite product of physical currents on the actual based
return path expands into physical insertion lists. No further identification
of an unspecified Fourier representative is needed for a placement. -/
theorem return_current_placement_expansion {n M : ℕ} (m : Fin M → ElectricMark) (d : Fin n → OrderedHopStep) :
    (∏ i, (m i).current (returnPath d)) = (∏ i, ((min 1 (m i).routingRadius : ℝ):ℂ)) *
      ∑ a : Fin M → Fin (n+1), ∑ c : (i : Fin M) → EndpointChoice (a i),
        ∫ r, (combinedTerm m a c r).eval (orderedHopStepAt d) ∂(Measure.pi (fun _ => hoppingSquare)) := by
  rw [return_current_representative]
  simp_rw [interpolation_sum]

/-- Each of these actual interpolation/placement integrands obeys the
charged-loop bound with enlarged fixed degree 2M. -/
theorem closed_placement_cost {n M : ℕ} (marks : Fin M → ElectricMark) (a : Fin M → Fin (n+2))
    (c : (i : Fin M) → EndpointChoice (a i)) (r : Fin M → ℝ × ℝ) (hs : ∀ i, (r i).1 ∈ Icc (0:ℝ) 1)
    {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (g : ℝ) {sign : Fin (n+2) → ℝ} (hMass : ∀ j, |sign j|=m) :
    let L := (combinedTerm marks a c r).chargedLoop sign
    Integrable (L.word g σ) ∧ (∫ p, ‖L.word g σ p‖) ≤
      (hoppingFourierBudget m g hσ (2*M) * (|g|/m)^n)*L.weight :=
  (combinedTerm marks a c r).charged_cost hm hσ g hMass ((combined_budget marks a c r hs).1)

end UV.SectorPlane.OrderedTwoBandPath
