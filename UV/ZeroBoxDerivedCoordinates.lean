import UV.ZeroBoxDerivedCube
import UV.ZeroBoxDerivedContact

/-! Every contact reads the marginal on its own set of distinct
photon labels. Its marginal integral is the original Wilson mark,
with the fraction of each photon kept inside the Fourier symbol. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator SchwartzMap
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

def coord (a : Multiset L) := a.toList.get

theorem coord_mem (a : Multiset L) (j : Fin a.toList.length) : coord a j∈a :=
  Multiset.mem_toList.mp (List.get_mem _ _)

theorem coord_injective {a : Multiset L} (ha : a.Nodup) : Function.Injective (coord a) := by
  apply List.nodup_iff_injective_get.mp
  exact Multiset.coe_nodup.mp (by rw [Multiset.coe_toList];exact ha)

theorem by_coord (q : L → V) (a : Multiset L) :
    flux q a=∑ i,q (coord a i) := by
  have he : (a.toList.map q).sum=∑ i,q (coord a i) := by
    rw [←Fin.sum_ofFn]
    have hh := List.map_ofFn (f:=a.toList.get) q
    rw [List.ofFn_get] at hh
    rw [hh]
    rfl
  rw [←he,←Multiset.sum_coe,←Multiset.map_coe,Multiset.coe_toList]
  rfl

variable (q : L → V) (r : Time)

theorem point_position (a b : Multiset L) (t : L → ℝ) :
    position (r,t) q a b =
      point (flux q b)+∑ i,fraction (t (coord a i)) • point (q (coord a i)) := by
  rw [position,slide,by_coord (fun i => fraction (t i) • q i) a]
  change spaceProjection _=spaceProjection _+∑ i,_ • spaceProjection (q (coord a i))
  rw [map_add,map_sum]
  simp only [map_smul]

theorem position_cont (a b : Multiset L) :
    Continuous (fun t => position (r,t) q a b) := by
  simp_rw [point_position]
  unfold fraction
  fun_prop

theorem position_congr {a : Multiset L} (b : Multiset L) {t v : L → ℝ}
    (he : ∀ i∈a,t i=v i) : position (r,t) q a b=position (r,v) q a b := by
  rw [point_position,point_position]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [he _ (coord_mem a i)]

variable [Fintype L] (u : Kind L) (f : 𝓢(Spatial,Matrix ι ι ℂ))

theorem single_average {a : Multiset L} (ha : a.Nodup) (b : Multiset L) (y : Spatial) :
    (∫ t,(frozen u a (position (r,t) q a b)).value f () y ∂cube L) =
      gradedWilsonMark f (dirs u a.toList) (point (flux q b))
        (fun j => point (q (coord a j))) y := by
  let g := fun t : Fin a.toList.length → ℝ =>
    jet f (dirs u a.toList) (y+(point (flux q b)+∑ j,t j • point (q (coord a j))))
  have hc : Continuous g := (jet_cont f _).comp (by fun_prop :
    Continuous (fun t : Fin a.toList.length → ℝ =>
      y+(point (flux q b)+∑ j,t j • point (q (coord a j)))))
  change _=∫ t,g t ∂cube (Fin a.toList.length)
  rw [←cube_restrict hc (coord_injective ha)]
  apply integral_congr_ae
  filter_upwards [cube_ae] with t ht
  have he (i : L) : fraction (t i)=t i := by
    rw [fraction,max_eq_right (ht i).1,min_eq_right (ht i).2]
  simp only [frozen_value,symbol_eq,point_position,he,g]

end UV.BoxLimit.Source
