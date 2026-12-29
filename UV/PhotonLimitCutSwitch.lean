import UV.PhotonLimitCutClock

/-! The switched hopping in temporal gauge and the signed propagation in the slab frame. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 110000

open ProbabilityTheory
open UV.SectorPlane UV.OpticalMoment UV.SlabPhoton.Vacuum
open UV.SlabPhoton
open Magnetic SlabKernel
open scoped ComplexInnerProductSpace
namespace Sew
variable {R σ:ℝ} (hr:1≤R) (hs:0<σ) (B:Background R) (q g c:ℝ)

open scoped Classical
open private bandOrientation from UV.ContinueTwoBandFourierSlab

theorem trim_m {X:Type} [MeasurableSpace X] (f:ℝ→X→X→ℂ)
    (h:Measurable (fun p:ℝ × X × X=>f p.1 p.2.1 p.2.2)) (D:Set ℝ) (A:Set X)
    (u:MeasurableSet D) (a:MeasurableSet A) (d:ℝ):
    Measurable (fun p:ℝ × X × X=>if p.1∈D ∧ p.2.1∈A ∧ p.2.2∈A then
      f (p.1-d) p.2.1 p.2.2 else 0):=by
  have w:MeasurableSet {p:ℝ × X × X|p.1∈D ∧ p.2.1∈A ∧ p.2.2∈A}:=
    (u.preimage measurable_fst).inter
      ((a.preimage measurable_snd.fst).inter (a.preimage measurable_snd.snd))
  have j:Measurable (fun p:ℝ × X × X=>(p.1-d,p.2)):=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  exact Measurable.ite w (h.comp j) measurable_const

def switched (L d:ℝ):AllStrength.Entry Spatial where
  hop t x y:=if t∈span L d ∧ x∈cube R ∧ y∈cube R then
    gauge (σ:=σ) B q g c (t-d) x y else 0
  m:=trim_m (gauge (σ:=σ) B q g c)
    (gauge_m B q g c (side_pos (zero_lt_one.trans_le hr)) hs)
    (span L d) (cube R) measurableSet_Ioo (twoBand_torus_cell_measurable ..) d
  C:=(gauge_b B q g c (side_pos (zero_lt_one.trans_le hr)) hs).choose
  nn:=(gauge_b B q g c (side_pos (zero_lt_one.trans_le hr)) hs).choose_spec.1
  b:=by
    intro t x y
    have a:=(gauge_b B q g c (side_pos (zero_lt_one.trans_le hr)) hs).choose_spec
    split_ifs with h
    · exact a.2 _ _ _ h.2.1 h.2.2
    rw [norm_zero]
    exact a.1

theorem time_step (M:Model false) (i:Bool) (t s d:ℝ) (h:s≠t):
    M.directSlot i (t+d) (s+d)=
      ((bandOrientation (!i) t s * exp (-M.m*|t-s|):ℝ):ℂ):=by
  rw [Model.directSlot,Model.bareSlot_explicit]
  change (if i then (if t+d<s+d then -(exp (M.m*(t+d-(s+d))):ℂ) else 0)
      else (if s+d<t+d then (exp (-M.m*(t+d-(s+d))):ℂ) else 0))=_
  rcases h.lt_or_gt with l|l
  · cases i <;> simp [bandOrientation,l,l.le,not_lt.mpr l.le,abs_of_pos (sub_pos.mpr l)]
  · cases i <;> simp [bandOrientation,l,not_le.mpr l,not_lt.mpr l.le,abs_of_neg (sub_neg.mpr l)]
    congr 1
    ring

end Sew
end UV.PhotonLimit
