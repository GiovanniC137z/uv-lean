import UV.PhysicalOpenGraph

/-! Undo the endpoint padding and identify the complete marked open
position word with its finite sum of Fourier placements. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement
variable {M n : ℕ}

def bareEndpoint (s : Bool) (m g σ : ℝ) (p : ℝ × Spatial) (x : EndData n) :=
  (g:ℂ)^n * endPhase p x *
    ((∏ j, (barePair (orderedHopSignedMass m (orderedHopBand s (j:Fin (n+1))))).1.positionDensity (x.1 j)) *
      (∏ j, (twoBandDisplacementDensity σ (x.2 j):ℂ)))

theorem endDensity_current (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark) (s : Bool)
    (m g : ℝ) {σ : ℝ} (hσ : 0<σ) (p : ℝ × Spatial) (x : EndData n) :
    (straightPlacement a mk).coefficient * endDensity a mk s m g σ p x =
      (straightPlacement a mk).eval (endSteps x) * bareEndpoint s m g σ p x := by
  have hp : 0 < twoBandDisplacementDensity σ 0 := by unfold twoBandDisplacementDensity; positivity
  have hn : (twoBandDisplacementDensity σ 0:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let A := straightPlacement a mk
  let T := fun j : Fin (n+1) => barePair (orderedHopSignedMass m (orderedHopBand s j))
  have he (j : Fin (n+1)) : hoppingSlotDensity (straightSlot a mk s m j) σ (endSteps x j) =
      A.slotFactors j (endSteps x j) * hoppingSlotDensity (T j) σ (endSteps x j) :=
    hopping_placed_density (atIndex A.insertions j) (T j) σ (endSteps x j)
  unfold endDensity
  simp_rw [he]
  rw [prod_mul_distrib,←placement_slot_product,prod_congr rfl (fun j (_ : j ∈ univ) =>
    show hoppingSlotDensity (T j) σ (endSteps x j) = (T j).1.positionDensity (x.1 j) *
      (twoBandDisplacementDensity σ (endSteps x j).2 : ℂ) by
        simp only [hoppingSlotDensity,T,orderedHop_bare_spatial,endSteps]),prod_mul_distrib,
    Fin.prod_univ_castSucc (fun j => (twoBandDisplacementDensity σ (endSteps x j).2:ℂ))]
  simp only [endSteps,Fin.snoc_castSucc,Fin.snoc_last,bareEndpoint,T,A]
  field_simp

/-- The insertions and the endpoint plane wave are taken before any
momentum integration. No endpoint heat factor is included in the result. -/
theorem complete_open_fourier (n : ℕ) (mk : Fin M → ElectricMark) (s : Bool)
    {m σ : ℝ} (hm : 0<m) (g : ℝ) (hσ : 0<σ) (p : ℝ × Spatial) :
    let A := fun x : EndData n => (∏ i, liftedCurrent (mk i) (endSteps x)) * bareEndpoint s m g σ p x
    Integrable A ∧ (∫ x, A x) = ∑ a : Fin M → Fin (n+1), endSymbol a mk s m g σ p := by
  intro A
  let F := fun (a : Fin M → Fin (n+1)) (x : EndData n) =>
    (straightPlacement a mk).coefficient * endDensity a mk s m g σ p x
  have hi a : Integrable (F a) := by
    have hv := terminalOpen_valid a mk s hm p le_rfl
    have h := ((terminalOpen a mk s m p).position_transform hσ g
      (fun j => abs_pos.mp ((hv.1 j).symm ▸ hm))).1
    simp only [F,endDensity_factor]
    exact (h.const_mul _).const_mul _
  have he : A = fun x => ∑ a, F a x := by
    funext x
    simp only [A,F,lifted_current_expansion,sum_mul,endDensity_current _ mk s m g hσ]
  rw [he]
  exact ⟨integrable_finset_sum _ (fun a _ => hi a),by
    rw [integral_finset_sum _ (fun a _ => hi a)]
    simp only [F,endSymbol,integral_const_mul]⟩

end UV.SectorPlane.OrderedTwoBandPath
