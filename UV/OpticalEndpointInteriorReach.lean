import UV.OpticalEndpointInteriorBridge

/-! A normalized row has positive mass somewhere. Connectedness of the open radial interval then makes every point reachable at some positive time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

theorem some_positive {t r : ℝ} (ht : 0<t) (hr : r∈core) :
    ∃ z∈core, 0<value t r z := by
  by_contra! h
  have e : neutralGroundTransition t r =ᵐ[radialMeasure] 0 := by
    filter_upwards [ae_core] with z hz
    have f := le_antisymm (h z hz) (neutral_friedrichs_kernel_nonnegative ht hr hz).1
    simp [neutralGroundTransition,show (neutralFriedrichsKernel t r z).re=0 from f]
  have k := neutral_ground_transition_mass ht hr
  rw [integral_congr_ae e,Pi.zero_def,integral_zero] at k
  exact zero_ne_one k

theorem diagonal_positive {t r : ℝ} (ht : 0<t) (hr : r∈core) : 0<value t r r := by
  have hp : 0<t/2 := by positivity
  obtain ⟨z,hz,h⟩ := some_positive hp hr
  simpa only [add_halves] using join_positive hp hp hr hr hz h
    (show 0<value (t/2) z r by rw [core_symm];exact h)

def Reach (r s : ℝ) := ∃ t : ℝ, 0<t ∧ 0<value t r s

theorem Reach.reverse {r s : ℝ} (h : Reach r s) : Reach s r := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,by rw [core_symm];exact h⟩

theorem Reach.concatenate {r z s : ℝ} (hr : r∈core) (hz : z∈core) (hs : s∈core)
    (h : Reach r z) (g : Reach z s) : Reach r s := by
  obtain ⟨a,ha,p⟩ := h
  obtain ⟨b,hb,q⟩ := g
  exact ⟨a+b,add_pos ha hb,join_positive ha hb hr hs hz p q⟩

theorem near_reach {r : ℝ} (hr : r∈core) : ∀ᶠ z in 𝓝 r, z∈core ∧ Reach r z := by
  have p : core∈𝓝 r := isOpen_Ioo.mem_nhds hr
  have q := (core_row 1 hr).continuousAt p
  filter_upwards [p,q.eventually (lt_mem_nhds (diagonal_positive one_pos hr))] with z hz e
  exact ⟨hz,1,one_pos,e⟩

theorem reach_everywhere {r s : ℝ} (hr : r∈core) (hs : s∈core) : Reach r s := by
  let U := {x | x∈core ∧ Reach r x}
  let V := {x | x∈core ∧ ¬Reach r x}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,e⟩
    filter_upwards [near_reach hx] with y hy
    exact ⟨hy.1,e.concatenate hr hx hy.1 hy.2⟩
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,e⟩
    filter_upwards [near_reach hx] with y hy
    exact ⟨hy.1,fun a => e (a.concatenate hr hy.1 hx hy.2.reverse)⟩
  have d : Disjoint U V := Set.disjoint_left.mpr fun _ h e => e.2 h.2
  have c : core ⊆ U ∪ V := fun x hx => (em (Reach r x)).imp (And.intro hx) (And.intro hx)
  have p : (core∩U).Nonempty := ⟨r,hr,hr,1,one_pos,diagonal_positive one_pos hr⟩
  exact (isPreconnected_Ioo.subset_left_of_subset_union hu hv d c p hs).2

end InteriorHeat

end UV.OpticalMoment
