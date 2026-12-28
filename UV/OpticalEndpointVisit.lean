import UV.OpticalEndpointCertificate
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! An unsplit visit shares its time between both sides of the photon bound. A cut visit is allowed two independent times only after Fourier integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
  {μ : Measure X} {ν : Measure Y} [SFinite ν] {R K : ℝ≥0∞}

def root (u : ℝ≥0∞) := u^((↑(2:ℕ):ℝ)⁻¹)
theorem root_sq (u : ℝ≥0∞) : root u^2=u :=
  ENNReal.rpow_inv_natCast_pow (by decide : 2≠0) u

theorem root_le {x y : ℝ≥0∞} (h : x^2≤y) : x≤root y := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
  rw [root_sq]
  exact h

theorem root_m : Measurable root := measurable_id.pow_const _

structure Side (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) where
  labels : List (Fin n)
  d : Y→Fin n→X→ℝ≥0∞
  meas : ∀ i,Measurable (fun p : Y × X=>d p.1 i p.2)

namespace Side
variable (A : Side X Y n)

def small (μ : Measure X) (ν : Measure Y) (R : ℝ≥0∞) :=
  ∀ᵐ y ∂ν, ∀ i∈A.labels,(∫⁻ z,A.d y i z ∂μ)≤R

def pay (y : Y) := factors A.labels (A.d y)

theorem joint : Measurable (Function.uncurry A.pay) := by
  suffices h : ∀ l : List (Fin n), Measurable (fun v : Y×Modes X n=>factors l (A.d v.1) v.2)
    from h A.labels
  intro l
  induction l with
  | nil =>
    simp only [factors,List.map_nil,List.prod_nil]
    exact measurable_const
  | cons i l ih =>
    exact ((A.meas i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).mul ih

def mix (ν : Measure Y) [SFinite ν] (w : Y→ℝ≥0∞) (m : Measurable w) : Mix X n where
  sample := Y
  ρ := ν
  w := w
  u y z := w y*A.pay y z
  wm := m
  um := (m.comp measurable_fst).mul A.joint

theorem valid {w : Y→ℝ≥0∞} (m : Measurable w) (h : (∫⁻ y,w y ∂ν)≤K)
    (a : A.small μ ν R) : (A.mix ν w m).certified μ R A.labels K := by
  refine ⟨h,?_⟩
  change ∀ᵐ y ∂ν,_
  filter_upwards [a] with y b
  exact ⟨A.d y,fun i hi=>⟨(A.meas i).comp (measurable_prodMk_left (x:=y)),b i hi⟩,fun _=>rfl⟩

def total (ν : Measure Y) (w : Y→ℝ≥0∞) (z : Modes X n) := ∫⁻ y,w y*A.pay y z ∂ν

theorem total_m {w : Y→ℝ≥0∞} (m : Measurable w) : Measurable (A.total ν w) :=
  (A.mix ν w m).eval_m

end Side

variable (A B : Side X Y n)
def separated (ν : Measure Y) (w : Y→ℝ≥0∞) (z : Modes X n) :=
  root (A.total ν w z*B.total ν w z)

theorem separated_bound {w : Y→ℝ≥0∞} (m : Measurable w) (h : (∫⁻ y,w y ∂ν)≤K)
    (a : A.small μ ν R) (b : B.small μ ν R) :
    Bound μ R A.labels B.labels K (separated A B ν w) :=
  ⟨root_m.comp ((A.total_m m).mul (B.total_m m)),fun _ _=>
    ⟨_,_,A.valid m h a,B.valid m h b,fun _=>le_of_eq (root_sq _)⟩⟩

def together (w : Y→ℝ≥0∞) (y : Y) (z : Modes X n) := w y*root (A.pay y z*B.pay y z)

theorem shared_visit {w : Y→ℝ≥0∞} (m : Measurable w) (z : Modes X n) :
    (∫⁻ y,together A B w y z ∂ν) ≤ 2*separated A B ν w z := by
  have p : Measurable (fun y=>A.pay y z) := A.joint.comp (measurable_prodMk_right (y:=z))
  have q : Measurable (fun y=>B.pay y z) := B.joint.comp (measurable_prodMk_right (y:=z))
  have u : Measurable (fun y=>together A B w y z) := m.mul (root_m.comp (p.mul q))
  have a:=integrated_pair ν u (m.mul p) (m.mul q) (fun y=>by
    dsimp only [together]
    rw [mul_pow,root_sq,sq]
    exact le_of_eq (by ac_rfl))
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
  rw [mul_pow,separated,root_sq]
  exact a.trans (mul_le_mul' (by norm_num : (2:ℝ≥0∞)≤2^2) le_rfl)

end Product

end UV.OpticalMoment
