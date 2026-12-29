import UV.MagneticConversionClosable

/-! The actual closed operator is the graph closure of the spatial readout on the common packet domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
local notation "Z" => Lp X 2 (volume:Measure S)
local notation "A3" => PiLp 2 (fun _:Fin 3=>Z)
variable {F:Free μ}
namespace Samples
variable (G:Samples F)
variable (b:ℂ)


def conversion:Interaction F (Triple μ) where
  graph:=(G.raw b).topologicalClosure
  closed:=(G.raw b).isClosed_topologicalClosure
  vanishes:=G.closable b
  common:=by
    refine G.dense.mono ?_
    intro v m
    obtain ⟨z,g⟩:=G.free v m
    obtain ⟨w,h⟩:=G.sample b v m
    exact ⟨z,w,g,(G.raw b).le_topologicalClosure (show (v,w)∈G.raw b from ⟨m,h⟩)⟩
  move:=by
    intro c
    refine ⟨push c,fun u v=>⟨fun k=>?_,fun k=>G.extend b k c⟩⟩
    have q:=G.extend b k (-c)
    rwa [push_cancel,←F.U_add,neg_add_cancel,F.U_zero] at q

theorem includes {v:X} {w:A3} (a:v∈G.D) (h:∀ i,⇑(w i)=ᵐ[volume] G.wave b i v):
    (v,w)∈(G.conversion b).graph:=(G.raw b).le_topologicalClosure (show (v,w)∈G.raw b from ⟨a,h⟩)

theorem empty {v:X} (m:v∈G.D) (e:∀ c,F.U c v=v) (k:∀ i,G.O i v=0):
    (v,0)∈(G.conversion b).graph:=by
  refine G.includes b m ?_
  intro i
  change ⇑(0:Z)=ᵐ[volume] G.wave b i v
  filter_upwards [Lp.coeFn_zero X 2 (volume:Measure S)] with x h
  rw [h,Pi.zero_apply,wave,e,k,smul_zero]

theorem form_value {v:X} (m:v∈G.D) {w:A3} (h:(v,w)∈(G.conversion b).graph):
    ‖w‖^2=‖b‖^2*∑ i,∫ c:S,‖G.O i (F.U c v)‖^2:=by
  obtain ⟨y,q⟩:=G.sample b v m
  have z:=(G.conversion b).graph.sub_mem h (G.includes b m q)
  change (v-v,w-y)∈(G.conversion b).graph at z
  rw [sub_self] at z
  rw [sub_eq_zero.mp ((G.conversion b).vanishes _ z),PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Free.lp_sq,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [q i] with x e
  rw [e,wave,norm_smul,mul_pow]


end Samples
end UV.Conversion
