import UV.ContinueFourierHoppingFractions
import UV.ContinueFourierHoppingPhysicalAllocation
import UV.ContinueFourierHoppingPhysicalMeasurable
import UV.ContinueOrderedCurrentLogFourier

/-! Assembly of the complete two-band hopping words. The label match is made
before any slot choices. The frequency match after all placements is proved
including repeated frequencies, all coincident marks and all soft branches. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

abbrev EndPosition (n : ℕ) := (j : Fin (n+2)) × EndpointChoice j

theorem card_endPosition (n : ℕ) :
    Fintype.card (EndPosition n) ≤ 2*(n+2)^2 := by
  unfold EndPosition EndpointChoice
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (n+2), (n+2)*2 := by
      apply sum_le_sum
      intro i _
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      exact Nat.mul_le_mul_right _ i.isLt
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Positions (d N : V → ℕ) := (v : V) → Fin (d v) → EndPosition (N v)

theorem positions_summable (d : V → ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {D : ℝ} (hD : 0 ≤ D) (W : ℝ)
    (term : (N : V → ℕ) → Positions d N → ℝ)
    (hn : ∀ N f, 0 ≤ term N f) (hb : ∀ N f, term N f ≤ W * ∏ v, D * r^(N v)) :
    Summable (fun N : V → ℕ => ∑ f : Positions d N, term N f) := by
  let T := fun (N : V → ℕ) (_ : HoppingFourierPlacements (fun v => 2*d v) N) =>
    |W| * ∏ v, (2^(d v)*D) * r^(N v)
  have h := hopping_fourier_allocations_summable (fun v => 2*d v) hr hr'
    (fun v => 2^(d v)*D) (fun _ => by positivity) |W| T (fun _ _ => by unfold T; positivity)
    (fun _ _ => le_rfl)
  apply h.of_nonneg_of_le (fun N => sum_nonneg fun f _ => hn N f)
  intro N
  apply (sum_le_sum (fun f _ => hb N f)).trans
  simp only [T,sum_const,card_univ,nsmul_eq_mul,Positions,HoppingFourierPlacements,Fintype.card_pi,
    prod_const,Fintype.card_fin,Nat.cast_prod,Nat.cast_pow]
  rw [mul_left_comm, mul_left_comm _ |W|, ←prod_mul_distrib, ←prod_mul_distrib]
  apply mul_le_mul (le_abs_self W) _ (by positivity) (abs_nonneg _)
  apply prod_le_prod (fun _ _ => by positivity)
  intro v _
  have hcard : (Fintype.card (EndPosition (N v)):ℝ) ≤ 2*((N v+2:ℕ):ℝ)^2 := by
    exact_mod_cast card_endPosition (N v)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard (d v)) (by positivity)).trans_eq
  rw [mul_pow, pow_mul]
  ring

variable {d N : V → ℕ}

def positionsAt (f : Positions d N) (v : V) (i : Fin (d v)) := (f v i).1

def placementAt (f : Positions d N) (v : V) (mk : Fin (d v) → ElectricMark) (r : Fin (d v) → ℝ × ℝ) :=
  combinedTerm mk (positionsAt f v) (fun i => (f v i).2) r

def bandMass (n : ℕ) (s : Bool) (m : ℝ) (i : Fin (n+2)) :=
  orderedHopSignedMass m (orderedHopBand s i)

def placedBand (f : Positions d N) (v : V) (s : Bool) (m : ℝ)
    (mk : Fin (d v) → ElectricMark) (r : Fin (d v) → ℝ × ℝ) :=
  (placementAt f v mk r).chargedLoop (bandMass (N v) s m)

omit [Fintype V] [DecidableEq V] in
theorem placedBand_valid (f : Positions d N) (v : V) (s : Bool) {m : ℝ} (hm : 0<m)
    (mk : Fin (d v) → ElectricMark) (r : Fin (d v) → ℝ × ℝ)
    (hr : ∀ i, (r i).1 ∈ Set.Icc (0:ℝ) 1) {M : ℕ} (hM : 2*d v ≤ M) :
    (placedBand f v s m mk r).valid m M ∧ ‖(placementAt f v mk r).coefficient‖ ≤ 1 := by
  have h := combined_budget mk (positionsAt f v) (fun i => (f v i).2) r hr
  exact ⟨chargedLoop_valid _ (fun _ => orderedHop_abs_signed_mass hm _) (h.1.trans hM),h.2⟩

open scoped Classical in
abbrev ScalarLabels (mk : (v : V) → Fin (d v) → ElectricMark) :=
  (v : V) × {i : Fin (d v) // (mk v i).isScalar}

omit [Fintype V] [DecidableEq V] in
theorem placedBand_labels (f : Positions d N) (s : V → Bool) (m : ℝ)
    (mk : (v : V) → Fin (d v) → ElectricMark) (r : (v : V) → Fin (d v) → ℝ × ℝ) :
    let L := fun v => placedBand f v (s v) m (mk v) (r v)
    ∃ R : HoppingFourierMark L ≃ ScalarLabels mk,
      ∀ i, ((L i.1).time i.2.1).marks.get i.2.2 = (mk (R i).1 (R i).2).frequency := by
  classical
  intro L
  have hc v := hopping_site_multiset_cover (fun i : {i // (mk v i).isScalar} => positionsAt f v i)
    (fun i => (mk v i).frequency) (fun j => ((L v).time j).marks)
    (combined_charged_scalar_multiset (mk v) (positionsAt f v) (fun i => (f v i).2) (r v)
      (bandMass (N v) (s v) m))
  choose R hR using hc
  exact ⟨Equiv.sigmaCongrRight R,fun i => hR i.1 i.2⟩

end UV.SectorPlane.OrderedTwoBandPath
