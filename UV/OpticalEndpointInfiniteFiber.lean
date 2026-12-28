import UV.OpticalEndpointInfiniteMarkMeas
import UV.OpticalEndpointInfinitePlan

/-! One common routed spatial tuple. A pair can occur at the same vertex. Its two marks use the same continuous geo-momentum frequency and the same choice of polarization. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model
structure Fiber (X : Type) [MeasurableSpace X] (n : ℕ) where
  M : Model
  k : X→Fin n→Spatial
  k_m : ∀ i,Measurable (fun x=>k x i)
  openAt : Bool→Fin n→Bool
  kind : Fin n→Bool

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

abbrev cost := K.M.widened
abbrev Path := K.M.Path
abbrev Base := K.Path × X × Modes ℝ n
abbrev Point (Y : Type) := K.Base × Y × Spatial
def pr := K.M.edgeCap (K.M.slice n)

def face (e : Bool) (p : K.Path) (x : X) (t : ℝ) (i : Fin n) (ν : ℝ) :=
  K.M.viewEnd (K.M.slice n) (K.openAt e i) (K.kind i) e p t (K.k x i) ν

def tips (e : Bool) (A : List (Fin n)) (p : K.Path) (x : X) (t : ℝ) (z : Modes ℝ n) :=
  (A.map fun i=>K.face e p x t i (z i)).prod

def side (e : Bool) (A : List (Fin n)) (p : K.Path) (x : X) : Side ℝ ℝ n where
  labels := A
  d t i ν := ‖K.face e p x t i ν‖ₑ^2
  meas i := (K.M.view_m (p:=fun _=>p) measurable_const measurable_fst
    (k:=fun _=>K.k x i) measurable_const measurable_snd
    (K.M.slice n) (K.openAt e i) (K.kind i) e).enorm.pow_const (2:ℕ)

theorem side_small (e : Bool) (A : List (Fin n)) {p : K.Path} (hp : K.M.inside p) (x : X) :
    (K.side e A p x).small volume K.M.slab (K.cost.pay K.pr p) :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h i _=>
    K.M.view_square (K.M.slice_pos n) (K.M.slice_le n) (K.openAt e i) (K.kind i) e hp
      (Ioc_subset_Icc_self h) (K.k x i)

theorem tips_sq (e : Bool) (A : List (Fin n)) (p : K.Path) (x : X) (t : ℝ) (z : Modes ℝ n) :
    ‖K.tips e A p x t z‖ₑ^2=(K.side e A p x).pay t z := by
  unfold tips Side.pay factors
  simp only [side]
  induction A with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.prod_cons,enorm_mul,mul_pow,ih,List.map_cons,List.prod_cons]

theorem tips_m {Ω : Type*} [MeasurableSpace Ω]
    {p : Ω→K.Path} {x : Ω→X} {t : Ω→ℝ} {z : Ω→Modes ℝ n}
    (hp : Measurable p) (hx : Measurable x) (ht : Measurable t) (hz : Measurable z)
    (e : Bool) (A : List (Fin n)) :
    Measurable (fun a=>K.tips e A (p a) (x a) (t a) (z a)) := by
  unfold tips
  induction A with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact measurable_const
  | cons i _ ih => exact (K.M.view_m hp ht ((K.k_m i).comp hx)
      ((measurable_pi_apply i).comp hz) (K.M.slice n) (K.openAt e i) (K.kind i) e).mul ih

theorem tips_c (e : Bool) (A : List (Fin n)) (p : K.Path) (x : X) (z : Modes ℝ n) :
    Continuous (fun t=>K.tips e A p x t z) := by
  unfold tips
  induction A with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact continuous_const
  | cons i _ ih => exact (K.M.view_continuous (K.M.slice_pos n) (K.openAt e i)
      (K.kind i) e p (K.k x i) (z i)).mul ih

theorem tips_bound (A B : List (Fin n)) (p : K.Path) (x : X) (t : ℝ) (z : Modes ℝ n) :
    ‖K.tips false A p x t z*K.tips true B p x t z‖ₑ≤
      root ((K.side false A p x).pay t z*(K.side true B p x).pay t z) := by
  apply root_le
  rw [enorm_mul,mul_pow,tips_sq,tips_sq]

end Fiber

end ContinuousLoop

end UV.OpticalMoment
