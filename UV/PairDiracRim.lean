import UV.PairDiracProduct
import UV.PairDiracWard
import UV.PairDiracNormalized
import UV.PairDiracExtract

/-! Double integration on one heat boundary. The common spectral
parameter is an integration variable. Uniformity holds after taking
the absolute value inside both integrals. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [DecidableEq ι]
  {u v q : X → ι → Momentum} {r : X → ι → ℝ}

def multiplier (s : Bool) (w : ℝ) := weight (rim w s)
abbrev circulation := (volume (α:=ℝ)).prod (volume (α:=Momentum))

theorem multiplier_cont (s : Bool) : Continuous (multiplier s) :=
  mult_cont .closed s

theorem multiplier_int (s : Bool) : Integrable (multiplier s) := by
  refine costR_int.mono' (multiplier_cont s).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  simpa only [multiplier,rim,point_re] using weight_bound _ (rim_mem w s)

def bareSide (u q : X → ι → Momentum) (S : Finset ι) (s : Bool) (x : X)
    (p : ℝ × Momentum) := lineTerm .closed (u x) (q x) S p.2 s p.1

theorem bare_uniform (s : Bool) (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hq : ∀ i,Continuous (fun x => q x i)) :
    Uniform circulation (bareSide u q S s) := by
  have h := jets_word (X:=X × ℝ) (u:=fun p => u p.1) (q:=fun p => q p.1)
    s continuous_snd (fun i => (hu i).comp continuous_fst) (fun _ => hn _)
    (fun i => (hq i).comp continuous_fst) ∅ packet S
  rw [packet_grade] at h
  exact layer_uniform (fiber_word h) (multiplier_cont s).measurable (multiplier_int s)

theorem rooted_side (s : Bool) (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i))
    (hv : ∀ i,Continuous (fun x => v x i)) (hd : ∀ x i,‖v x i‖≤1) :
    ∃ A, Uniform circulation A ∧ ∀ x w k,
      multiplier s w • jet (w,s) (u x) (fun i => r x i • v x i) S packet S k=
        (∏ i∈S,r x i) • A x (w,k) := by
  obtain ⟨B,hB,eB⟩ := normalize_jet (X:=X × ℝ) (u:=fun p => u p.1)
    (v:=fun p => v p.1) (r:=fun p => r p.1) s continuous_snd
    (fun i => (hu i).comp continuous_fst) (fun _ => hn _)
    (fun i => (hr i).comp continuous_fst) (fun i => (hv i).comp continuous_fst)
    (fun _ => hd _) S packet S (Finset.Subset.refl S)
  rw [packet_grade] at hB
  refine ⟨_,layer_uniform (fiber_word hB) (multiplier_cont s).measurable (multiplier_int s),?_⟩
  intro x w k
  have h := eB (x,w) k
  dsimp only at h
  rw [h,smul_comm]
  rfl

end UV.PairPlane.Diagonal
