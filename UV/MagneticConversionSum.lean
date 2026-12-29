import UV.MagneticConversionRoot
import UV.MagneticConversionSupport

/-! Graph of the free root intersected with the domain of the closed conversion operator. The inner product of the graph is the shifted bare form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  {F:Free μ}

structure Interaction (F:Free μ) (Y:Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] where
  graph : Submodule ℂ (Lp ℂ 2 μ × Y)
  closed : IsClosed (graph:Set (Lp ℂ 2 μ × Y))
  vanishes : ∀ w,(0,w)∈graph→w=0
  common : Dense {v|∃ z w,F.Root v z ∧ (v,w)∈graph}
  move : ∀ c:S,∃ T:Y ≃ₗᵢ[ℂ] Y,∀ v w,(F.U c v,T w)∈graph ↔ (v,w)∈graph

namespace Interaction
variable (B:Interaction F Y)
local notation "W" => WithLp 2 (X × WithLp 2 (X × Y))

def form :Submodule ℂ W where
  carrier:={p| F.Root p.fst p.snd.fst ∧ (p.fst,p.snd.snd)∈B.graph}
  zero_mem':=⟨F.root_zero,B.graph.zero_mem⟩
  add_mem' := by
    rintro u v ⟨h,k⟩ ⟨p,q⟩
    exact ⟨h.add p,B.graph.add_mem k q⟩
  smul_mem' := by
    rintro c u ⟨h,k⟩
    exact ⟨h.smul c,B.graph.smul_mem c k⟩

theorem form_closed : IsClosed (B.form:Set W):=by
  apply IsSeqClosed.isClosed
  intro u z m h
  have p:Continuous (fun v:W=>v.fst):=(WithLp.prod_continuous_ofLp _ _ _).fst
  have q:Continuous (fun v:W=>v.snd.ofLp):=(WithLp.prod_continuous_ofLp _ _ _).comp
    (WithLp.prod_continuous_ofLp _ _ _).snd
  refine ⟨F.root_limit ((p.tendsto z).comp h) ((q.fst.tendsto z).comp h) (fun n=>(m n).1),?_⟩
  exact B.closed.mem_of_tendsto (((p.prodMk q.snd).tendsto z).comp h) (.of_forall fun n=>(m n).2)

abbrev Space:=↥B.form
instance complete [CompleteSpace Y] : CompleteSpace B.Space:=B.form_closed.completeSpace_coe

theorem root (v:B.Space) :F.Root v.val.fst v.val.snd.fst:=v.property.1
theorem graph_mem (v:B.Space):(v.val.fst,v.val.snd.snd)∈B.graph:=v.property.2

def incl : B.Space→L[ℂ] X :=
  LinearMap.mkContinuous (LinearMap.mk (AddHom.mk (fun v:B.Space=>v.val.fst) (fun _ _=>rfl))
    (fun _ _=>rfl)) 1 (fun v=>by rw [one_mul];exact WithLp.norm_fst_le _ v.val)

theorem incl_eq (v:B.Space): B.incl v=v.val.fst:=rfl
theorem inject : Function.Injective B.incl:=by
  apply (injective_iff_map_eq_zero _).mpr
  intro v e
  rw [incl_eq] at e
  have q:=B.root v
  have p:=B.graph_mem v
  rw [e] at q p
  have a:=q.unique F.root_zero
  have b:=B.vanishes _ p
  apply Subtype.ext
  exact congrArg (WithLp.toLp 2) (Prod.ext e
    (congrArg (WithLp.toLp 2) (Prod.ext a b)))

theorem dense :DenseRange B.incl:=by
  refine B.common.mono ?_
  rintro v ⟨z,w,a,b⟩
  exact ⟨⟨WithLp.toLp 2 (v,WithLp.toLp 2 (z,w)),a,b⟩,rfl⟩

end Interaction
end UV.Conversion
