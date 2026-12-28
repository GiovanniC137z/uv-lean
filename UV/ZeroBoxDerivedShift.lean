import UV.ZeroBoxDerivedBlocks

/-! An incoming photon translates exactly the prefix to its left.
This equality holds at each carrier momentum before any loop,
interpolation or chord integration. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m r : ℝ) (u : Kind L)
  (s : Aux L) (q : L → V) (x : RootMomentum)

theorem push_chart (p : V) : pushMode p x=x+orderedPhotonChart p := by
  rfl

theorem position_tail (a b : Multiset L) (i : L) :
    position s q a (i ::ₘ b)=point (q i)+position s q a b := by
  rw [position,flux_cons,add_assoc,position]
  exact map_add spaceProjection _ _

theorem drift_tail (a b : Multiset L) (i : L) :
    drift q a (i ::ₘ b)=orderedPhotonChart (q i)+drift q a b := by
  rw [drift,Multiset.add_cons,flux_cons,chart_sum]
  rfl

theorem shifted_vtx (a b : Multiset L) (i : L) :
    (cell u s q a (i ::ₘ b)).vtx H x.2 =
      (cell u s q a b).vtx H (pushMode (q i) x).2 := by
  classical
  by_cases ha : spatial u a
  · simp only [cell,if_pos ha,Block.vtx,frozen_value,position_tail,pushMode,
      Prod.snd_add,add_assoc]
  simp only [cell,if_neg ha,Block.vtx]

theorem shifted_block (a b : Multiset L) (i : L) :
    blockValue H m r (cell u s q a (i ::ₘ b)) x =
      blockValue H m r (cell u s q a b) (pushMode (q i) x) := by
  rw [blockValue,blockValue,shifted_vtx]
  congr 2
  change x+drift q a (i ::ₘ b)=pushMode (q i) x+drift q a b
  rw [drift_tail,push_chart,add_assoc]

theorem shifted_inverse (a b : Multiset L) (i : L) :
    x+(cell u s q (i ::ₘ a) b).shift =
      pushMode (q i) x+(cell u s q a b).shift := by
  change x+drift q (i ::ₘ a) b=pushMode (q i) x+drift q a b
  rw [drift_cons,push_chart,add_assoc]

theorem head_spatial (a b : Multiset L) (i : L) (hi : u i≠none) (ha : spatial u a) :
    (cell u s q (i ::ₘ a) b).vtx H x.2 =
      (cell u s q a b).fresh H (dir u i) (x.2+fraction (s.2 i) • point (q i)) := by
  classical
  have hc := (spatial_cons u i a).mpr ⟨hi,ha⟩
  simp only [cell,if_pos ha,if_pos hc,Block.vtx,Block.fresh,
    frozen_value,fresh_value,position_cons,add_assoc]

theorem head_temporal (a b : Multiset L) (ha : ¬spatial u a)
    (k : Fin 3) (y : Spatial) :
    (cell u s q a b).fresh H (axis k) y=0 := by
  simp only [cell,if_neg ha,Block.fresh]

theorem single_cell (i : L) (b : Multiset L) :
    x+(cell u s q {i} b).shift=pushMode (q i) x+orderedPhotonChart (flux q b) := by
  change x+drift q (i ::ₘ 0) b=_
  rw [drift_cons,drift,zero_add,push_chart,add_assoc]

theorem singleton_position (i : L) (b : Multiset L) :
    x.2+position s q {i} b =
      (x+orderedPhotonChart (flux q b)).2+fraction (s.2 i) • point (q i) := by
  simp only [position,slide,flux,Multiset.map_singleton,Multiset.sum_singleton]
  change x.2+spaceProjection (_+_) =
    x.2+spaceProjection _+_ • spaceProjection _
  rw [map_add,map_smul,add_assoc]

end UV.BoxLimit.Source
