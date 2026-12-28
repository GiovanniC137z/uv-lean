import UV.HeatLinkChiralKernel
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Physical periodic distance on the four-dimensional locked chart. Lifts need not stay inside the chosen cell. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

abbrev V := OSFourSpace
abbrev Frame := NormalReciprocalBasis
abbrev Net (b : Frame) := NormalReciprocalLattice b
variable (b : Frame)
def sep (x y : V) := Metric.infDist (x-y) ((Net b) : Set V)

theorem sep_pos (x y : V) : 0≤sep b x y := Metric.infDist_nonneg
theorem sep_self (x : V) : sep b x x=0 := by
  exact Metric.infDist_zero_of_mem (by rw [sub_self]; exact Submodule.zero_mem _)
theorem sep_cont : Continuous (fun p : V × V => sep b p.1 p.2) :=
  (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_snd)

theorem sep_le (x y : V) (w : Net b) :
    sep b x y ≤ ‖(w:V)+(y-x)‖ := by
  apply (Metric.infDist_le_dist_of_mem (x:=x-y) (s:=(Net b : Set V)) w.property).trans_eq
  rw [dist_comm,dist_eq_norm]
  congr 1
  abel

theorem short (x y : V) : ∃ w : Net b,sep b x y=‖(w:V)+(y-x)‖ := by
  have hc : IsClosed ((Net b) : Set V) :=
    by change IsClosed ((Net b).toAddSubgroup : Set V); exact AddSubgroup.isClosed_of_discrete
  obtain ⟨w,hw,he⟩ := hc.exists_infDist_eq_dist ⟨0,Submodule.zero_mem _⟩ (x-y)
  refine ⟨⟨w,hw⟩,he.trans ?_⟩
  rw [dist_comm,dist_eq_norm]
  congr 1
  change w-(x-y)=w+(y-x)
  abel

theorem sep_symm (x y : V) : sep b x y=sep b y x := by
  have h (a c : V) : sep b a c ≤ sep b c a := by
    obtain ⟨w,hw⟩ := short b c a
    rw [hw,←norm_neg]
    apply (sep_le b a c (-w)).trans_eq
    rw [Submodule.coe_neg]
    congr 1
    abel
  exact le_antisymm (h x y) (h y x)

theorem sep_tri (x y z : V) : sep b x z≤sep b x y+sep b y z := by
  obtain ⟨u,hu⟩ := short b x y
  obtain ⟨v,hv⟩ := short b y z
  rw [hu,hv]
  apply (sep_le b x z (u+v)).trans
  rw [Submodule.coe_add,show (u:V)+v+(z-x)=((u:V)+(y-x))+((v:V)+(z-y)) by abel]
  exact norm_add_le ..

end UV.SlabPhoton.Periodic
