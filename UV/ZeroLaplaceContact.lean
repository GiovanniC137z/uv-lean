import UV.ZeroLaplaceSwap

/-! The exact rational densities a and b, with their contact signs.
Only the positive radial integrals in the manuscript enter the proof. -/
noncomputable section
open MeasureTheory Real UV.SectorPlane UV.RelativeSoft
namespace UV.OutsideNormalization

set_option maxHeartbeats 1500000

def a (t : ℝ) := 24*t/(1+t)^4
def b (t : ℝ) := 24*(2-3*t+2*t^2)/(2+t)^5

theorem density_pos (t : ℝ) : 0 < 2-3*t+2*t^2 := by nlinarith [sq_nonneg (4*t-3)]

theorem a_formula {x : ℝ} (hx : 0 < x) :
    Transfers (chordLinearIntegrand x) (fun t => exp (-(x*t))*a t) := by
  have L := laplace_monomial zero_lt_one hx
  have h := transfer_add (transfer_sub (transfer_sub (transfer_scale 4 (L 1 0))
    (transfer_scale 2 (L 2 0))) (transfer_scale 2 (L 2 1))) (transfer_scale 4 (L 3 1))
  refine transfer_congr h ?_ ?_
  · intro y hy
    norm_num [leg,expMonomial,chordLinearIntegrand,Nat.factorial]
    field_simp
    ring
  · intro t ht
    norm_num [leg,expMonomial,a,Nat.factorial]
    field_simp
    ring

theorem b_formula {x : ℝ} (hx : 0 < x) :
    Transfers (chordAIntegrand x) (fun t => exp (-(x*t))*b t) := by
  have L := laplace_monomial two_pos hx
  have h := transfer_sub (transfer_add (transfer_sub (transfer_add (transfer_sub
    (transfer_scale 4 (L 1 0)) (transfer_scale 4 (L 2 0))) (transfer_scale 4 (L 3 0)))
    (transfer_scale 2 (L 2 1))) (transfer_scale 8 (L 3 1))) (transfer_scale 8 (L 4 1))
  refine transfer_congr h ?_ ?_
  · intro y hy
    norm_num [leg,expMonomial,chordAIntegrand,Nat.factorial]
    field_simp
    ring
  · intro t ht
    norm_num [leg,expMonomial,b,Nat.factorial]
    field_simp
    ring

theorem laplace_chordB {x : ℝ} (hx : 0 < x) :
    chordB x = ∫ t, exp (-(x*t)) * a t ∂positive :=
  (chord_b_eq_integral_linear hx).trans (a_formula hx).2.2

theorem laplace_chordA {x : ℝ} (hx : 0 < x) :
    chordA x = ∫ t, exp (-(x*t)) * b t ∂positive := (b_formula hx).2.2

theorem A_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ chordA x := by
  rw [laplace_chordA hx]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have h := density_pos t
  unfold b
  positivity

theorem A_decreasing {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : chordA y ≤ chordA x := by
  have hy := hx.trans_le h
  rw [laplace_chordA hx,laplace_chordA hy]
  refine integral_mono_ae (b_formula hy).2.1 (b_formula hx).2.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have hd := density_pos t
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h ht.le))) (by unfold b; positivity)

end UV.OutsideNormalization