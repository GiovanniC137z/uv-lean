import UV.HeatBulkModel

/-! One subsequence and one limit probability work for all positions and all four-polarization tests. Charge and heat depth are fixed throughout. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
namespace Model
variable (M:Model) (B:Box)

open TopologicalSpace
structure Run (M:Model) (t:ℕ→Box) where
  large:Large t
  P:Law
  chart:Chart (M.law ∘ t) P PhotonLimit.Basis
  X:V→V→P.H
  reads:∀ x v,chart.Match (fun n=>M.atBox (t n) x v) (X x v)

theorem choose_run (t:ℕ→Box) (h:Large t):
    ∃ r:ℕ→ℕ,StrictMono r ∧ Nonempty (M.Run (t ∘ r)):=by
  obtain ⟨a,d⟩:=exists_dense_seq (V×V)
  let u (n:ℕ) (z:V×V):=M.atBox (t n) z.1 z.2
  let b (i:ℕ):=PhotonLimit.allowance M.δ ((size*‖(a i).2‖)^2)
  have l (n i:ℕ):Tail (M.law (t n)) (u n (a i)) (b i):=M.tail _ _ _
  have g (z:V×V) (ε:ℝ) (p:0<ε):∃ i,∀ n,dist (u n z) (u n (a i))≤ε:=by
    let f:=fun y:V×V=>M.price*(dist z.1 y.1*‖z.2‖+dist z.2 y.2)
    have q:f z<ε:=by simpa [f] using p
    have c:Continuous f:=by unfold f;fun_prop
    obtain ⟨i,x⟩:=d.mem_nhds ((c.tendsto z).eventually (gt_mem_nhds q))
    exact ⟨i,fun n=>(M.at_dist _ _ _ _ _).trans (le_of_lt x)⟩
  obtain ⟨r,w,P,C,Y,j,_⟩:=extract (M.law ∘ t) u a b l g
  exact ⟨r,w,⟨⟨(show Tendsto _ _ _ from h).comp w.tendsto_atTop,P,C,
    fun x v=>Y (x,v),fun x v=>j (x,v)⟩⟩⟩

end Model
end Volume
end UV.HeatBulk
