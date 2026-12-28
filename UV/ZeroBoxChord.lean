import UV.ZeroBoxCut
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A fixed nonexceptional injection cannot force a harmonic line. For a tree edge, either another edge crosses its cut or a marked vertex supplies the nonzero transfer. The first case is a proper affine constraint in independent chord variables. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

def spaceProjection : V →ₗ[ℝ] Spatial where
  toFun := point
  map_add' := by
    intro x y
    ext i
    simp [point,ordered_photon_chart_space]
  map_smul' := by
    intro a x
    ext i
    simp [point,ordered_photon_chart_space]

theorem has_spatial : ∃ x : V,point x ≠ 0 := by
  let a : Spatial := EuclideanSpace.single 0 1
  refine ⟨orderedPhotonChart.symm (0,a),?_⟩
  rw [point,MeasurableEquiv.apply_symm_apply]
  exact norm_pos_iff.mp (by simp [a])

def chordMap (U : Finset (Fin n)) : Chart R →ₗ[ℝ] Spatial :=
  ∑ c : R.Chord,S G U c • spaceProjection.comp (LinearMap.proj c)

theorem chord_formula (U : Finset (Fin n)) (z : Chart R) :
    chordMap G R U z = ∑ c : R.Chord,S G U c • point (z c) := by
  simp only [chordMap,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]
  rfl

def IsCut (e : R.tree) (U : Finset (Fin n)) :=
  S G U e ≠ 0 ∧ ∀ i ∈ R.tree,i ≠ e.val → S G U i=0

theorem conservation {e : R.tree} {U : Finset (Fin n)} (h : IsCut G R e U)
    (b : Fin n → V) (z : Chart R) :
    (∑ j ∈ U,point (b j)) =
      S G U e • point (R.flow b z e) + chordMap G R U z := by
  rw [chord_formula]
  have he := G.cut_balance R b z U
  rw [←Fintype.sum_subtype_add_sum_subtype (fun i => i∈R.tree)] at he
  rw [show Subtype.fintype (fun i => i∈R.tree) = Finset.Subtype.fintype R.tree
    from Subsingleton.elim _ _] at he
  simp only [R.chord_flow] at he
  refine he.trans (congrArg (· + ∑ c : R.Chord,S G U c • point (z c)) ?_)
  apply Fintype.sum_eq_single e
  intro i hi
  change S G U i • point (R.flow b z i) = 0
  rw [h.2 i i.property (fun he' => hi (Subtype.ext he')),zero_smul]

theorem chord_nonzero (U : Finset (Fin n)) (i : R.Chord) (hi : S G U i ≠ 0) :
    chordMap G R U ≠ 0 := by
  obtain ⟨x,hx⟩ := has_spatial
  let z : Chart R := fun j => if j=i then x else 0
  have he : chordMap G R U z = S G U i • point x := by
    rw [chord_formula,Fintype.sum_eq_single i,show z i=x by simp [z]]
    intro j hj
    rw [show z j=0 by simp [z,hj],show point 0=0 from map_zero spaceProjection,smul_zero]
  intro hz
  rw [hz,LinearMap.zero_apply] at he
  exact smul_ne_zero hi hx he.symm

theorem cut_nonzero {e : R.tree} {U : Finset (Fin n)} (h : IsCut G R e U)
    {b : Fin n → V} (hb : G.Nonexceptional b) :
    chordMap G R U ≠ 0 ∨ (∑ j∈U,point (b j)) ≠ 0 := by
  by_cases hU : Disjoint U G.marked
  · obtain ⟨i,hi,hc⟩ := G.noBridge U hU e ((cut_cross G U _).mp h.1)
    have hs := (cut_cross G U _).mpr hc
    exact Or.inl (chord_nonzero G R U ⟨i,fun he => hs (h.2 i he hi)⟩ hs)
  exact Or.inr (hb.2 U hU)

end UV.BoxLimit