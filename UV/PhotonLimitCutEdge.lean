import UV.PhotonLimitCutSwitch

/-! The translated upper and lower bands intertwine with the same unitary, including the adjoint hop and the minus sign. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.SectorPlane UV.OpticalMoment UV.SlabPhoton.Vacuum
open UV.SlabPhoton
open Magnetic SlabKernel
open scoped ComplexInnerProductSpace
namespace Sew
variable {R σ:ℝ} (hr:1≤R) (hs:0<σ) (B:Background R) (q g c:ℝ)

open scoped Classical

theorem edge (M:Model false) (L d:ℝ) (h:0≤d-L) (e:d+L≤M.T) (i:Bool):
    let A:=switched hr hs B q g c L d
    let hp:=side_pos (zero_lt_one.trans_le hr)
    (slide M R L d h e).Directed (clock B q c)
      (M.fullEdge (if i then A.dagger else A) i)
      (twoBandBoundedSlabHop (!i) B.cf B.cs M.hm.le q g hs hp hp hp):=by
  intro A hp
  constructor
  · refine ae_of_all _ fun x=>ae_of_all _ fun y a=>?_
    have b:y.1∉span L d:=fun f=>a ⟨f,mem_univ _⟩
    cases i <;> simp [Model.fullEdge,A,AllStrength.Entry.dagger,switched,b]
  filter_upwards [in_space R L] with x u
  filter_upwards [in_time R L,in_space R L,distinct R L x.1] with y r v l
  have b:y.1+d∈span L d:=by
    rcases r with ⟨m,n⟩
    exact ⟨by linarith,by linarith⟩
  change (clock B q c).val x*(M.directSlot i (x.1+d) (y.1+d)*
    (if i then A.dagger else A).hop (y.1+d) x.2 y.2)=
    twoBandSlabHopKernel (!i) B.field B.scalarPart M.m q g σ
      (side R) (side R) (side R) x y*(clock B q c).val y
  erw [time_step M i _ _ _ l,twoBandSlabHopKernel,if_pos (And.intro u v),twoBandDirectedSlabHop,
    ←clock_mul B q c]
  cases i <;> simp only [A,AllStrength.Entry.dagger,switched,b,u,v,and_self,if_true,
    Bool.false_eq_true,if_false,add_sub_cancel_right,gauge,map_mul,starRingEnd_self_apply,Bool.not_false,Bool.not_true,Prod.mk.eta] <;> ring

end Sew
end UV.PhotonLimit
