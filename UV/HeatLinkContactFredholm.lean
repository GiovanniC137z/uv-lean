import UV.HeatLinkContactSections
import UV.HeatLinkContactCompose
import UV.HeatLinkContactLimits

/-! The infinite determinant inherits uniform relative estimates for all ordered mixed contacts of a real skew family. No trace norm control of derivatives is used. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {I : Type} [DecidableEq I]
variable {u : Connection b → HSKernel I} {r : Connection b → ℝ} {n : ℕ} {A C H : ℝ}

theorem fredholm
    (nr : ∀ B, 0 ≤ r B) (ha : 0 < A) (a1 : A ≤ 1) (hc : 0 ≤ C)
    (hu : ∀ x, ‖u x‖ ≤ H) (p : A*H ≤ 1)
    (sk : ∀ x i j, matrixEntry (u x) i j = -conj (matrixEntry (u x) j i))
    (d : ∀ B, Along u B)
    (bd : ∀ B, Book r (n+1) (fun _ => A*C*r B) (diff u B)) :
    Book r n (fun x => charge (n+1) C*(Real.exp 2*‖hsDet (u x)‖)) (hsDet ∘ u) := by
  let P (s : Finset I) (x : Connection b) := Real.exp 2*‖cut s (u x)‖
  have cg := zero_le_one.trans (charge_ge hc (n+1))
  have z (s : Finset I) : Book r (n+1) (fun x => charge (n+1) C*P s x) (cut s ∘ u) :=
    compose nr ha hc (cut_smooth s) (fun x =>
      cut_relative s (sk x) ha a1 ((mul_le_mul_of_nonneg_left (hu x) ha.le).trans p)) d bd
  refine limit_book nr (M:=charge (n+1) C*(Real.exp 2*Real.exp (H^2/2)))
    (by positivity) ?_ z (fun x => hs_det_limit (u x)) ?_
  · intro s x
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (exp_pos 2).le) cg
    exact (cut_price s (u x)).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hu x) 2) (by norm_num)))
  · intro x
    exact ((hs_det_limit (u x)).norm.const_mul _).const_mul _


end UV.SlabPhoton.Contact
