import UV.ZeroBoxDerivedSupport
import UV.ZeroBoxSegment

/-! Affine routing is forced by the suffixes of the ordered list.
Every carrier receives the entire incident transfer. A contact
receives the downstream transfer and a separate fraction of each
transfer on that contact. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace
variable {L : Type}

abbrev Time := Icc (-1:ℝ) 1
abbrev Aux (L : Type) := Time × (L → ℝ)
abbrev Args (L : Type) := Aux L × (L → OSFourSpace)

def lapse (s : Aux L) := s.1.val

theorem lapse_abs (s : Aux L) : |lapse s|≤1 := abs_le.mpr s.1.property

theorem lapse_meas : Measurable (lapse (L:=L)) := measurable_subtype_coe.comp measurable_fst

def flux (q : L → V) (a : Multiset L) := (a.map q).sum

def slide (s : Aux L) (q : L → V) (a : Multiset L) :=
  flux (fun i => fraction (s.2 i) • q i) a

theorem flux_cons (q : L → V) (a : Multiset L) (i : L) :
    flux q (i ::ₘ a)=q i+flux q a := by simp [flux]

theorem flux_add (q : L → V) (a b : Multiset L) :
    flux q (a+b)=flux q a+flux q b := by simp [flux]

theorem flux_eq {q p : L → V} {a : Multiset L} (h : ∀ i∈a,q i=p i) :
    flux q a=flux p a := by
  unfold flux
  rw [Multiset.map_congr rfl h]

variable [Fintype L] [DecidableEq L]

theorem flux_count (q : L → V) (a : Multiset L) :
    flux q a=∑ i,(a.count i:ℝ) • q i := by
  induction a using Multiset.induction_on with
  | empty => simp [flux]
  | @cons i a ih =>
    simp only [flux_cons,ih,Multiset.count_cons,Nat.cast_add,add_smul,Finset.sum_add_distrib]
    rw [add_comm (q i)]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [hj]
    · simp

def carrierPath (a : Multiset L) : PathData (Aux L) L where
  offset _ := 0
  h := measurable_const
  ratio i _ := a.count i
  meas _ := measurable_const
  bound _ := ⟨_,fun _ => le_rfl⟩

def linkPath (b a : Multiset L) : PathData (Aux L) L where
  offset _ := 0
  h := measurable_const
  ratio i s := (b.count i:ℝ)+(a.count i:ℝ)*fraction (s.2 i)
  meas i := by unfold fraction;fun_prop
  bound i := by
    refine ⟨(b.count i:ℝ)+(a.count i:ℝ),fun s => (norm_add_le ..).trans ?_⟩
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) (fraction_bound _))

theorem carrier_vec (s : Aux L) (q : L → V) (a : Multiset L) :
    (carrierPath a).vec (s,q)=flux q a := by
  simp only [PathData.vec,carrierPath,zero_add,flux_count]

theorem link_vec (s : Aux L) (q : L → V) (b a : Multiset L) :
    (linkPath b a).vec (s,q)=flux q b+slide s q a := by
  simp only [PathData.vec,linkPath,zero_add,slide,flux_count,add_smul,mul_smul,Finset.sum_add_distrib]

theorem chart_sum (u v : V) :
    orderedPhotonChart (u+v)=orderedPhotonChart u + orderedPhotonChart v := by
  apply Prod.ext
  · simp [ordered_photon_chart_time]
  exact map_add spaceProjection u v

end UV.BoxLimit.Source
