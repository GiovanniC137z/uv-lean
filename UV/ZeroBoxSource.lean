import UV.ZeroBoxMark
import UV.ZeroBoxRow

/-! The actual rooted source, with time vertices, Wilson vertices and translated vertices. Differentiate the shift operator at zero and recover continuous regularity on every open inverse row. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator SchwartzMap ComplexInnerProductSpace ContDiff
variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {E : Type} {q : Z → E → V}

variable {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [DecidableEq K] {m : ℝ}

variable [FirstCountableTopology Z] (U : CTRootedSource Z P K) (H : RootedHopping ι)
  (hw : ∀ i j,Continuous (U.weight i j)) (hf : ∀ i j,Flowing (U.vertex i j))
  {x : Z → RootMomentum} (hx : Continuous x) (hx' : Measurable x)

omit [FirstCountableTopology Z] in
theorem temporal_jet (w : CTRootedVertex Z P) (v : P) (vs : List P) :
    Continuous (fun s => ctJet (v::vs) (w.V (ι:=ι) s (x s)) 0) := by
  cases w <;> simp only [CTRootedVertex.V] <;> exact continuous_const

include hw hf hx hx'

theorem source_contact (v : P) (vs : List P) (i j : K) :
    Continuous (fun s => ctJet (v::vs)
      ((U.action H).operator m (fun _ => 1) i j s (x s)) 0) := by
  have h₁ (s : Z) (l : Fin (U.count i)) := ((U.vertex i l).temporal_contacts H).smooth s (x s)
  have h₂ (s : Z) (l : Fin (U.count i)) := ((U.vertex i l).spatial_contacts H).smooth s (x s)
  simp only [CTAction.operator_jet,Complex.ofReal_one,one_smul]
  refine Continuous.add ?_ ?_
  · change Continuous (fun s => ctJet (v::vs) (fun y => ∑ l∈U.edges i j,
      U.weight i l s • (U.vertex i l).V (ι:=ι) s (x s) y) 0)
    let J := fun (s : Z) (l : Fin (U.count i)) (y : P) => U.weight i l s • (U.vertex i l).V (ι:=ι) s (x s) y
    have he (s : Z) := ctJet_sum (U.edges i j) (J s)
      (fun l => (h₁ s l).const_smul _) (v::vs) 0
    simp only [J,ctJet_factor] at he
    simp only [he]
    exact continuous_finset_sum _ fun l _ =>
      (hw i l).smul (temporal_jet (x:=x) (U.vertex i l) v vs)
  · change Continuous (fun s => ctJet (v::vs) (fun y => ∑ l∈U.edges i j,
      U.weight i l s • (U.vertex i l).W H s (x s) y) 0)
    let J := fun (s : Z) (l : Fin (U.count i)) (y : P) => U.weight i l s • (U.vertex i l).W H s (x s) y
    have he (s : Z) := ctJet_sum (U.edges i j) (J s)
      (fun l => (h₂ s l).const_smul _) (v::vs) 0
    simp only [J,ctJet_factor] at he
    simp only [he]
    exact continuous_finset_sum _ fun l _ =>
      (hw i l).smul (contact_cont H _ (hf i l) hx hx' v vs)

end UV.BoxLimit