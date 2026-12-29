import UV.PhotonLimitDerivatives

/-! The vector potential and magnetic tests. A common sequence works for every real Schwartz triple, including all transverse triples. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)


def channel (f:Tests) (τ:View) (i:Fin 3):Joint G.law:=G.beam (restore (f i)) (axis i).val τ
def smear (f:Tests) (τ:View):Joint G.law:=∑ i,G.channel f τ i
def potential (f:Tests) (τ:View):G.law.H:=(G.smear f τ).2
def magnetic (f:Tests) (τ:View):G.law.H:=G.potential (curl f) τ
def wire (f:Tests) (τ:View) (n:ℕ):Input:=(G.smear f τ).1 n

theorem smear_mem (f:Tests) (τ:View):G.smear f τ∈G.bond:=
  G.bond.sum_mem (fun i _=>G.beam_mem (restore (f i)) (axis i).val τ)

theorem wire_sum (f:Tests) (τ:View) (n:ℕ):
    G.wire f τ n=∑ i,(G.channel f τ i).1 n:=map_sum (read G.law n) (G.channel f τ) Finset.univ

theorem sides (f:Tests) (σ τ:View) (n:ℕ) (V:Submodule ℝ (Input×Input))
    (h:∀ i,((G.channel f σ i).1 n,(G.channel f τ i).1 n)∈V):
    (G.wire f σ n,G.wire f τ n)∈V:=by
  rw [wire_sum,wire_sum]
  have r:(∑ i,((G.channel f σ i).1 n,(G.channel f τ i).1 n))∈V:=V.sum_mem (fun _ _=>h _)
  convert r using 1

theorem wire_moved (f:Tests) (n:ℕ) (h:Event):
    (G.wire f plain n,G.wire f (move h) n)∈(G.S n).moved h:=
  G.sides f _ _ n _ fun i=>G.translate_beam (restore (f i)) (axis i).val n h

theorem wire_reflected (f:Tests) (n:ℕ) (h:Future f):
    (G.wire f turn n,G.wire f plain n)∈(G.S n).reflected:=
  G.sides f _ _ n _ fun i=>G.reflect_beam (restore (f i)) (axis i).val n (h i).restore

theorem wire_match (f:Tests) (τ:View):
    G.chain.Match (fun n=>(G.D n).A (G.wire f τ n)) (G.potential f τ):=
  G.measured (G.smear_mem f τ)

end Family
end Cell
end UV.PhotonLimit
