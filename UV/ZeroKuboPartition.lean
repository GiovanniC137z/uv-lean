import UV.ZeroKuboCell

/-! Measurable finite meshes of the actual cell. There is no regularity assumption on their weights and empty cells cause no singular factors. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Metric
open scoped Classical
variable {I : Type} {b : Frame} {ε : ℝ}

structure Partition (b : Frame) (ε : ℝ) (I : Type) where
  pt : I → V
  pick : V → I
  meas : ∀ i,MeasurableSet {x | pick x=i}
  near : ∀ x ∈ ZSpan.fundamentalDomain b,dist x (pt (pick x))≤ε

theorem finite_choice (s : Finset V) (ε : ℝ) :
    ∃ f : V → V, Measurable f ∧ (∀ x,f x ∈ insert 0 s) ∧
      ∀ x v,v∈s → dist x v<ε → dist x (f x)≤ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f,hf,hg,h⟩ := ih
    refine ⟨fun x => if x ∈ ball a ε then a else f x,
      Measurable.ite measurableSet_ball measurable_const hf,?_,?_⟩
    · intro x
      have h' := hg x
      dsimp only
      split
      · simp
      simp only [Finset.mem_insert] at h' ⊢
      tauto
    · intro x v hv hd
      dsimp only
      split
      · exact (mem_ball.mp ‹_›).le
      next h' =>
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact False.elim (h' (mem_ball.mpr hd))
        exact h x v hv hd

theorem exists_partition (b : Frame) (he : 0<ε) :
    ∃ s : Finset V, Nonempty (Partition b ε s) := by
  classical
  have hc := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x : V => ball x ε)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self he⟩)
  obtain ⟨f,hf,hg,h⟩ := finite_choice s ε
  let pick := fun x => (⟨f x,hg x⟩ : ↥(insert 0 s))
  refine ⟨insert 0 s,⟨⟨Subtype.val,pick,?_,?_⟩⟩⟩
  · intro i
    simp only [Subtype.ext_iff,pick]
    exact hf (measurableSet_singleton _)
  · intro x hx
    obtain ⟨v,hv,hx'⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact h x v hv (mem_ball.mp hx')

variable (P : Partition b ε I)
def atom (i : I) := {x | P.pick x=i}
def amount (i : I) := (cellVolume b).real (atom P i)
def shifted (y x : V) := P.pick (ZSpan.fract b (x+ -y))
def sample (y : V) (i : I) := P.pt i+y

theorem atom_meas (i : I) : MeasurableSet (atom P i) := P.meas i
theorem amount_nn (i : I) : 0≤amount P i := measureReal_nonneg

theorem shifted_meas (y : V) (i : I) : MeasurableSet {x | shifted P y x=i} :=
  (roll b (-y)).measurable (P.meas i)

theorem shifted_amount (y : V) (i : I) :
    (cellVolume b).real {x | shifted P y x=i} = amount P i := by
  have h := (roll b (-y)).measure_preimage (atom_meas P i).nullMeasurableSet
  exact congrArg ENNReal.toReal h

theorem sample_near (y x : V) :
    ∃ w : Net b,dist ((w:V)+x) (sample P y (shifted P y x))≤ε := by
  refine ⟨-ZSpan.floor b (x+ -y),?_⟩
  have he := P.near _ (ZSpan.fract_mem_fundamentalDomain b (x+ -y))
  rw [show (((-ZSpan.floor b (x+ -y) : Net b):V)+x)=ZSpan.fract b (x+ -y)+y by
    rw [←select_image];abel,sample,dist_add_right]
  exact he

end UV.SlabPhoton.Periodic
