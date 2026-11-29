import UV.ContinueOrderedHopJointFourier

/-! Composition of the position-space factors produced by source insertions
and basepoint interpolation. Any number may occupy the same physical hop. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace UV.SectorPlane

inductive HoppingSlotInsertion where
  | timeShift (β : ℝ)
  | spaceShift (b : Spatial)
  | pulse (ν : ℝ)
  | timeDerivative
  | link (v : UnitVector Spatial) (q : Spatial)

def HoppingSlotInsertion.factor (I : HoppingSlotInsertion) (u : OrderedHopStep) : ℂ :=
  match I with
  | .timeShift β => openingFourierWave β u.1
  | .spaceShift b => twoBandDisplacementWave b u.2
  | .pulse ν => hoppingPulse ν u.1
  | .timeDerivative => Complex.I*(u.1:ℂ)
  | .link v q => twoBandLineMode v q u.2

abbrev HoppingSlotPair := HoppingCarrierSlot × HoppingSpatialSlot

def HoppingSlotInsertion.apply (I : HoppingSlotInsertion) (S : HoppingSlotPair) : HoppingSlotPair :=
  match I with
  | .timeShift β => ({ S.1 with shift := S.1.shift+β }, S.2)
  | .spaceShift b => (S.1, { S.2 with shift := S.2.shift+b })
  | .pulse ν => ({ S.1 with marks := ν :: S.1.marks }, S.2)
  | .timeDerivative => ({ S.1 with derivatives := S.1.derivatives+1 }, S.2)
  | .link v q => (S.1,S.2.withMark v q)

def hoppingSlotDensity (S : HoppingSlotPair) (σ : ℝ) (u : OrderedHopStep) : ℂ :=
  S.1.positionDensity u.1 * S.2.positionDensity σ u.2

private theorem single_position (I : HoppingSlotInsertion) (S : HoppingSlotPair) (σ : ℝ) (u : OrderedHopStep) :
    hoppingSlotDensity (I.apply S) σ u = I.factor u * hoppingSlotDensity S σ u := by
  cases I <;> simp only [hoppingSlotDensity,HoppingSlotInsertion.apply,HoppingSlotInsertion.factor,
    HoppingCarrierSlot.position_translate,HoppingCarrierSlot.position_extra_pulse,
    HoppingCarrierSlot.position_extra_derivative,HoppingSpatialSlot.position_translate,
    HoppingSpatialSlot.position_with_mark] <;> ring

def hoppingPlacedSlot (L : List HoppingSlotInsertion) (S : HoppingSlotPair) :=
  L.foldr HoppingSlotInsertion.apply S

theorem hopping_placed_mass (L : List HoppingSlotInsertion) (S : HoppingSlotPair) :
    (hoppingPlacedSlot L S).1.signedMass = S.1.signedMass := by
  induction L with
  | nil => rfl
  | cons a _ ih => cases a <;> exact ih

theorem hopping_placed_density (L : List HoppingSlotInsertion) (S : HoppingSlotPair) (σ : ℝ) (u : OrderedHopStep) :
    hoppingSlotDensity (hoppingPlacedSlot L S) σ u =
      (L.map (fun i => i.factor u)).prod * hoppingSlotDensity S σ u := by
  induction L with
  | nil => simp [hoppingPlacedSlot]
  | cons a l ih =>
    change hoppingSlotDensity (a.apply (hoppingPlacedSlot l S)) σ u = _
    rw [single_position,ih,List.map_cons,List.prod_cons,mul_assoc]

/-- Integrating the physically updated, shifted and differentiated Fourier
word is exactly inserting the indicated factors into its configuration word.
The pointed sector denominator is preserved in every temporal update. -/
theorem orderedHop_placed_joint_fourier {n : ℕ} {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (S : Fin (n+1+1) → HoppingSlotPair) (L : Fin (n+1+1) → List HoppingSlotInsertion)
    (hMass : ∀ i, |(S i).1.signedMass| = m) :
    ((2*Real.pi)^4)⁻¹ • (∫ p : OrderedHopStep, ∏ j,
      ((hoppingPlacedSlot (L j) (S j)).1.value p.1 *
        ((hoppingPlacedSlot (L j) (S j)).2.value σ p.2 : ℂ))) =
      ∫ d : Fin (n+1) → OrderedHopStep, ∏ j,
        (((L j).map (fun i => i.factor (orderedHopStepAt d j))).prod *
          hoppingSlotDensity (S j) σ (orderedHopStepAt d j)) := by
  rw [orderedHop_joint_fourier_closure hm hσ (fun j => (hoppingPlacedSlot (L j) (S j)).1)
    (fun j => (hoppingPlacedSlot (L j) (S j)).2) (fun i => by rw [hopping_placed_mass,hMass])]
  apply integral_congr_ae (ae_of_all _ fun d => Finset.prod_congr rfl fun j _ => ?_)
  exact hopping_placed_density (L j) (S j) σ (orderedHopStepAt d j)


structure HoppingPlacement (N : ℕ) where
  coefficient : ℂ
  insertions : List (Fin N × HoppingSlotInsertion)


def HoppingSlotInsertion.grade : HoppingSlotInsertion → ℕ
  | .timeShift _ | .spaceShift _ => 0
  | .pulse _ | .timeDerivative | .link _ _ => 1

end UV.SectorPlane
