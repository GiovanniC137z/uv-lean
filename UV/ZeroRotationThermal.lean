import UV.ZeroRotationHop
import UV.ZeroThermalNative
import UV.ZeroAxialGrid

/-! For the one-loop heat symbol the uncontracted contact and bubble also rotate separately, at every transfer. No photon Ward limit is needed for this step. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.HeatMaxwell UV.ThermalTrace
variable {L : Motion} (S : SpinAction L) {a m : ℝ} (ha : 0<a) (hm : 0<m)

include ha in
theorem mark_at_zero {r : ℕ} (u : Fin r → UnitVector K) (k : K) :
    markedSourceHop a u 0 Finset.univ k = mark a u k := by
  have h := straight_chord_fourier ha u 0 k 0
  simpa [markedSourceHop,phase,contactAverage,chordShift] using h

include ha in
theorem move_mark {r : ℕ} (u : Fin r → UnitVector K)
    (hu : ∀ i,L (u i).val=(u i).val) (k : K) :
    mark a u (L k) = rotate S (mark a u k) := by
  have h := heat_contact S u u (fun _ => 1)
    (fun i => by rw [hu,one_smul]) 0 a Finset.univ k
  rw [show L ∘ (0:Q r) = 0 by funext i; exact map_zero L,
    mark_at_zero ha,mark_at_zero ha] at h
  simpa using h

variable (hl : L (lockedUnit softTransverse).val = (lockedUnit softTransverse).val)
include ha hm hl

theorem move_block {r : ℕ} (c : ℝ) (b : Fin (r+1) → ℝ) (p k : K) :
    (transferVertex softTransverse c b (L p)).block m a (L k) =
      rotate S ((transferVertex softTransverse c b p).block m a k) := by
  let u := fun _ : Fin (r+1) => lockedUnit softTransverse
  let X := fun t => k+chordShift (c • p) (fun i => b i • p) t
  rw [Vertex.block,Vertex.block,rotate_mul,heat_inverse S hm]
  simp only [transferVertex,Vertex.contact,contactAverage,map_add,map_smul]
  rw [←(rotate S).integral_comp_comm]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro t
  have h := move_mark S ha u (fun _ => hl) (X t)
  simpa only [u,X,chordShift,map_add,map_smul,map_sum] using h

theorem move_response (p k : K) :
    thermalResponse m a softTransverse (L p) (L k) =
      thermalResponse m a softTransverse p k := by
  obtain ⟨T⟩ := spin_action L
  simp only [thermalResponse,contactTerm,bubbleTerm,move_block T ha hm hl,←rotate_mul,rotate_trace]

end UV.HeatRotation