import UV.PairDiracRepairDiagrams
import UV.PairDiracRepairJoint

/-! Wick matching is purely discrete. A tested end consumes no matter mark. An internal end consumes exactly one mark on the indicated mode and frequency up to orientation. This derives the entire joint majorant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {n : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
abbrev Sample (n : ℕ) (X : Type) := PhaseSpace (Fin n) X

inductive Wired (M : Model) (i : Fin n) (b : Kind) :
    Option Probe → List (Leg (Sample n X)) → Prop where
  | probe (f : Probe) : Wired M i b (some f) []
  | mark (d : Leg (Sample n X)) (hk : d.kind=b)
      (hp : ∀ z, ‖kick d z‖ = ‖orderedTorusMomentum M.δ (z.1 i).1‖)
      (ht : ∀ z, |d.freq z| = |(z.1 i).2|) : Wired M i b none [d]

theorem Wired.payment {M : Model} {i : Fin n} {b : Kind} {f l}
    (h : Wired (X:=X) M i b f l) (a : ℝ) (z : Sample n X) :
    cost a l z = face M b a f (z.1 i) := by
  cases h with
  | probe => rfl
  | mark d hk hp ht =>
    rw [cost,List.map_singleton,List.prod_singleton,endPrice,hk,face,matter,endCost,endCost,hp]
    cases b with
    | transverse => rfl
    | coulomb => rw [timeCost,timeCost,scalarWidth,scalarWidth,ht]

def Matched (M : Model) (L : Fin n → Line) (l : List (Leg (Sample n X))) :=
  ∃ u v : Fin n → List (Leg (Sample n X)),
    (∀ i, Wired M i (L i).kind (L i).left (u i)) ∧
    (∀ i, Wired M i (L i).kind (L i).right (v i)) ∧
    l.Perm (List.ofFn (fun i => u i ++ v i)).flatten

theorem Matched.payment {M : Model} {L : Fin n → Line} {l : List (Leg (Sample n X))}
    (h : Matched M L l) (a : ℝ) (z : Sample n X) :
    cost a l z = wickPay M a L z.1 := by
  obtain ⟨u,v,hu,hv,hp⟩ := h
  rw [cost_perm a hp z,cost_join,List.map_ofFn,Fin.prod_ofFn,wickPay]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (cost_append a (u i) (v i) z).trans
    (congrArg₂ (· * ·) ((hu i).payment a z) ((hv i).payment a z))

theorem graph_bound (p : Parameters) (L : Fin n → Line) (ρ : Measure X)
    [IsFiniteMeasure ρ] {μ : Measure Y} [SFinite μ] {A : Sample n X → Y → ℂ} {l}
    (h : Diagram p μ A l) (hw : Matched p.model L l) :
    ∃ B : ℝ, Absolute (((photons (Fin n)).prod ρ).prod μ)
      (combined p.model L A) B :=
  joint_graph p.model L ρ p.ha h.estimate (hw.payment p.a)

end UV.FixedShell
