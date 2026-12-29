import UV.HeatLinkVariationKernel
import UV.CriticalWilsonMarks
import UV.HeatLinkCoverWilson

/-! Labelled, possibly repeated probes on a single oriented Wilson chord. Supremum norms are taken on the real lifted fields themselves. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {σ : ℝ} (hs : 0<σ) (e : ℝ)
variable (S : List (Connection b)) (F B : Connection b)
open UV.RelativeSoft.Chord

def sup (B : Connection b) := ⨆ x, ‖B.A x‖

theorem sup_le : sup B ≤ B.M := ciSup_le B.hb

theorem le_sup (x : V) : ‖B.A x‖ ≤ sup B :=
  le_ciSup (f:=fun y => ‖B.A y‖) ⟨B.M,fun _ ⟨y,h⟩ => h ▸ B.hb y⟩ x

theorem nn : 0 ≤ sup B := (norm_nonneg _).trans (le_sup B 0)

def size (B : Connection b) := |e| * sup B

theorem size_nn : 0 ≤ size e B := mul_nonneg (abs_nonneg _) (nn _)

def scale (S : List (Connection b)) := (S.map (size e)).prod

theorem scale_nn : 0 ≤ scale e S := by
  induction S with
  | nil => simp [scale]
  | cons A S h => exact mul_nonneg (size_nn _ _) h

def angleAt (B : Connection b) (x z : V) := e * line B.A x z

def dot (B : Connection b) (x z : V) := ((angleAt e B x z : ℝ):ℂ)*Complex.I

def factor (S : List (Connection b)) (x z : V) := (S.map fun B => dot e B x z).prod

def lift (σ e : ℝ) (S : List (Connection b)) (F : Connection b)
    (x z : V) (i j : Fin 4) := factor e S x z * liftedEntry σ e F.A x z i j

theorem dot_size (x z : V) : ‖dot e B x z‖ = |angleAt e B x z| := by
  simp only [dot,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem dot_le (x z : V) : ‖dot e B x z‖ ≤ size e B*‖z‖ := by
  rw [dot_size,angleAt,abs_mul,size,mul_assoc]
  exact mul_le_mul_of_nonneg_left (line_size (le_sup B) x z) (abs_nonneg _)

theorem factor_le (x z : V) : ‖factor e S x z‖ ≤ scale e S*‖z‖^S.length := by
  induction S with
  | nil => simp [factor,scale]
  | cons A S h =>
    simp only [factor,scale,List.map_cons,List.prod_cons,List.length_cons,norm_mul]
    apply (mul_le_mul (dot_le e A x z) h (norm_nonneg _) (mul_nonneg (size_nn _ _)
      (norm_nonneg _))).trans_eq
    rw [pow_succ,scale]; ring

theorem prepend (x z : V) (i j : Fin 4) :
    lift σ e (B::S) F x z i j = dot e B x z * lift σ e S F x z i j := by
  simp [lift,factor,mul_assoc]

include hs in
theorem lift_le (x z : V) (i j : Fin 4) :
    ‖lift σ e S F x z i j‖ ≤
      scale e S * liftCost σ S.length * liftSize (2*σ) z := by
  rw [lift,norm_mul]
  apply (mul_le_mul (factor_le e S x z) (lift_entry_le hs ..) (norm_nonneg _)
    (mul_nonneg (scale_nn _ _) (by positivity))).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lift_moment hs S.length z) (scale_nn e S)


end UV.SlabPhoton.Contact
