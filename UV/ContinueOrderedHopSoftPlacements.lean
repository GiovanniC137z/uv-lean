import UV.ContinueOrderedHopSoftCurrent
import UV.ContinueOrderedCurrentModes

/-! The soft routing is used only below the cutoff, as in the manuscript.
Every finite family of labelled source variations admits the exact placement
sum, including repeated marks at one hop and zero incident momenta. -/

noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

def ElectricMark.routingRadius (m : ElectricMark) : ℝ :=
  match m.polarization with
  | .density => ‖m.momentum‖
  | .spatial _ => Real.sqrt (m.frequency^2 + ‖m.momentum‖^2)

/-- Coefficient of one actual slot after any soft radial factor is removed. -/
def ElectricMark.routedSlot (m : ElectricMark) (P : OrderedTwoBandPath) (j : ℕ) : ℂ :=
  let ν := m.frequency
  let p := m.momentum
  let Q := Real.sqrt (ν^2+‖p‖^2)
  match m.polarization with
  | .density =>
    if ‖p‖ ≤ 1 then P.routedDifference j 0 0 1 0 p (orderedHopSoftDirection p)*P.pulse j ν
    else spatialWave p (P.position j)*P.pulse j ν
  | .spatial e =>
    (⟪e.val,P.step j⟫:ℂ) * if Q ≤ 1 then
      (∫ s in (0:ℝ)..1, P.routedDifference j s (ν/Q) (‖p‖/Q) ν p (orderedHopSoftDirection p))
    else P.hopWave j ν p

theorem ElectricMark.current_routed (m : ElectricMark) (P : OrderedTwoBandPath) :
    m.current P = ((min 1 m.routingRadius : ℝ):ℂ) * ∑ j : Fin P.hops, m.routedSlot P j := by
  rw [Fin.sum_univ_eq_sum_range]
  rcases m with ⟨ν,p,_|e⟩
  · by_cases hs : ‖p‖ ≤ 1
    · simpa only [current,routedSlot,routingRadius,if_pos hs,min_eq_right hs] using P.density_soft_routing ν p
    · simp only [current,routedSlot,routingRadius,if_neg hs,min_eq_left (le_of_not_ge hs),
        Complex.ofReal_one,one_mul,density]
  · by_cases hs : Real.sqrt (ν^2+‖p‖^2) ≤ 1
    · simpa only [current,routedSlot,routingRadius,if_pos hs,min_eq_right hs] using P.transverse_soft_routing ν p e
    · simp only [current,routedSlot,routingRadius,if_neg hs,min_eq_left (le_of_not_ge hs),
        Complex.ofReal_one,one_mul,spatialCurrent]

/-- The exact product of the conserved currents from all labelled source
derivatives contains one radial gain per soft endpoint. The finite placement
sum is over actual labelled hops. -/
theorem orderedHop_current_product_routing {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ElectricMark)
    (P : OrderedTwoBandPath) :
    (∏ i, (m i).current P) = (∏ i, ((min 1 (m i).routingRadius : ℝ):ℂ)) *
      ∑ a : ι → Fin P.hops, ∏ i, (m i).routedSlot P (a i) := by
  classical
  simp_rw [ElectricMark.current_routed]
  rw [prod_mul_distrib,Finset.prod_univ_sum]
  simp

/-- At fixed electric order the possible basepoint-derivative allocations
are polynomial in the number of hops. A choice records a marking slot and
a prefactor slot together with its temporal or spatial type. -/
theorem orderedHop_soft_choices (N M : ℕ) :
    Fintype.card (Fin M → Fin N × (Fin N × Bool)) = (2*N^2)^M := by
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

end UV.SectorPlane.OrderedTwoBandPath
