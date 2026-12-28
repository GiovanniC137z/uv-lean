import UV.OpticalEndpointBulkFace
import UV.OpticalEndpointVisit

/-! Actual complex half-line products are retained through the time transform. Each orientation has one copy of a paired frequency label, with no restriction on coincidence at a hop. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product

abbrev Modes4 (n : ℕ) := Modes Beam n

structure Bundle (n : ℕ) where
  ids : List (Fin n)
  tip : Fin n→Tip

namespace Model
variable {cal : Bool} (M : Model cal) {n : ℕ}

theorem width_c : Continuous M.width := continuous_const.mul
  (continuous_abs.rpow_const (p:=M.E.γ) (fun _=>Or.inr M.E.hg.le))

theorem primitive_c (p : M.Path) (z : Photon) : Continuous (fun t=>M.primitive p t z) := by
  have h : Continuous (M.aperture p) := M.width_c.comp p.val.continuous
  exact intervalIntegral.continuous_primitive (fun a b =>
    ((Complex.continuous_ofReal.comp (continuous_exp.comp (h.neg.mul (continuous_const (y:=‖M.momentum z.1‖))))).mul
      (UV.opening_fourier_wave_continuous z.2)).intervalIntegrable a b) 0

theorem face_c (e : Bool) (p : M.Path) (z : Photon) (a : Tip) :
    Continuous (fun t=>M.face e p t z a) := by
  have h : Continuous (fun t=>M.tip p t z a) := by
    cases a with
    | space | bulk _ =>
      have d : Continuous (fun t=>M.trans (p.val t) z) :=
        ((M.pulse_cont.comp p.val.continuous).mul (continuous_exp.comp
          (((M.width_c.comp p.val.continuous).mul (continuous_const (y:=‖M.momentum z.1‖))).neg))).mul continuous_const
      exact (Complex.continuous_ofReal.comp d).mul (UV.opening_fourier_wave_continuous _)
    | gauss =>
      by_cases u : z.1=0
      · simp only [tip,halfG,if_pos u]; exact continuous_const
      · simp only [tip,halfG,if_neg u]
        exact (M.primitive_c p z).div_const _
    | test => exact continuous_const
    | moving U d => exact M.packed_c p z U d
  cases e
  · exact h
  · exact continuous_star.comp h

theorem beam_c (e : Bool) (p : M.Path) (z : Beam) (d : Tip) :
    Continuous (fun t=>M.beamEnd e p t z d) :=
  continuous_const.mul ((Complex.continuous_ofReal.comp
    (vertical_c (a:=M.aperture p) (M.width_c.comp p.val.continuous) z.2 d)).mul
    (M.face_c e p z.1 d))

def tips (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :=
  (A.ids.map fun i=>M.beamEnd e p t (z i) (A.tip i)).prod

def side (e : Bool) (A : Bundle n) (p : M.Path) : Side Beam ℝ n where
  labels := A.ids
  d t i z := ‖M.beamEnd e p t z (A.tip i)‖ₑ^2
  meas i := (M.beam_m (p:=fun _=>p) measurable_const measurable_fst measurable_snd
    (A.tip i) e).enorm.pow_const (2:ℕ)

theorem side_small (e : Bool) (A : Bundle n) {p : M.Path} (hp : M.inside p) :
    (M.side e A p).small beamLaw M.slab (M.pay M.lineCost p) :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h i _=>
    M.beam_cost hp (Ioc_subset_Icc_self h) (A.tip i) e

theorem tips_sq (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :
    ‖M.tips e A p t z‖ₑ^2=(M.side e A p).pay t z := by
  unfold tips Side.pay factors
  simp only [side]
  induction A.ids with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.prod_cons,enorm_mul,mul_pow,ih,List.map_cons,List.prod_cons]

theorem tips_m {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {t : Ω→ℝ} {z : Ω→Modes4 n}
    (hp : Measurable p) (ht : Measurable t) (hz : Measurable z) (e : Bool) (A : Bundle n) :
    Measurable (fun a=>M.tips e A (p a) (t a) (z a)) := by
  unfold tips
  induction A.ids with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact measurable_const
  | cons i _ ih => exact (M.beam_m hp ht ((measurable_pi_apply i).comp hz) (A.tip i) e).mul ih

theorem tips_c (e : Bool) (A : Bundle n) (p : M.Path) (z : Modes4 n) :
    Continuous (fun t=>M.tips e A p t z) := by
  unfold tips
  induction A.ids with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact continuous_const
  | cons i _ ih => exact (M.beam_c e p (z i) (A.tip i)).mul ih

theorem tips_bound (A B : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :
    ‖M.tips false A p t z*M.tips true B p t z‖ₑ≤
      root ((M.side false A p).pay t z*(M.side true B p).pay t z) := by
  apply root_le
  rw [enorm_mul,mul_pow,tips_sq,tips_sq]

end Model

end UV.OpticalMoment
