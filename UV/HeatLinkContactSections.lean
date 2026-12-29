import UV.HeatLinkContactTrace
import UV.HeatLinkContactBook

/-! A relative estimate near each skew Hilbert–Schmidt source. Constants and radius are uniform in the finite section. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
open Matrix
open scoped Matrix.Norms.Frobenius
variable {I : Type} [DecidableEq I] (s : Finset I)

theorem section_square (a : HSKernel I) : squareSum (hsSection s a) ≤ ‖a‖^2 := by
  rw [←frobenius_square]
  exact pow_le_pow_left₀ (norm_nonneg _) (hs_section_norm _ _) 2

def cut (a : HSKernel I) := regularizedDet (hsSection s a)

theorem cut_smooth : ContDiff ℂ ∞ (cut s) := by
  have p : ContDiff ℂ ∞ (fun a : HSKernel I => ((0:ℂ), a)) :=
    contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def,restoredCut,Complex.exp_zero,one_mul,cut] using
    (cut_regular s).comp p

theorem cut_price (a : HSKernel I) : ‖cut s a‖ ≤ Real.exp (‖a‖^2/2) :=
  (regularized_det_bound _).trans
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (section_square s a) (by norm_num)))

theorem cut_relative {a : HSKernel I}
    (ha : ∀ i j, matrixEntry a i j = -conj (matrixEntry a j i))
    {r : ℝ} (h : 0 < r) (u : r ≤ 1) (p : r*‖a‖ ≤ 1)
    (z : HSKernel I) (hz : ‖z-a‖ ≤ r) :
    ‖cut s z‖ ≤ Real.exp 2 * ‖cut s a‖ := by
  have hs : (hsSection s a)ᴴ = -hsSection s a := by
    ext i j
    change conj (matrixEntry a j i) = -matrixEntry a i j
    rw [ha i j,neg_neg]
  have q : r^2*squareSum (hsSection s a) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (section_square s a) (sq_nonneg r)).trans
    rw [←mul_pow]
    simpa using pow_le_pow_left₀ (mul_nonneg h.le (norm_nonneg _)) p 2
  have b := perturb _ (hsSection s (z-a)) hs h u q
    ((section_square s _).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2))
  rw [show hsSection s (z-a) = hsSection s z - hsSection s a from rfl,add_sub_cancel] at b
  exact b


end UV.SlabPhoton.Contact
