import UV.WilsonWienerScalar
import UV.ContinueWilsonVisitInverse

/-! The axial Gaussian Fourier coefficients have total variation exactly two.
A centered finite difference represents multiplication by 1−cos h. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset Filter UnitAddTorus
open scoped Topology

def heatAxis (t : ℝ) (n : ℤ) : ℝ := exp (-t*(n:ℝ)^2)
def heatStep (t : ℝ) (n : ℤ) : ℝ := heatAxis t n-heatAxis t (n+1)
def heatDifference (t : ℝ) (n : ℤ) : ℝ := (heatStep t n-heatStep t (n-1))/2

private theorem axis_summable {t : ℝ} (ht : 0<t) : Summable (heatAxis t) := by
  unfold heatAxis
  simpa only [neg_mul] using ExtendNativeHolonomy.normalWinding_gaussian_summable ht

theorem heat_step_variation {t : ℝ} (ht : 0<t) : HasSum (fun n => |heatStep t n|) 2 := by
  let a := fun n : ℕ => heatAxis t (n:ℤ)
  have sa : Summable a := (axis_summable ht).comp_injective Int.ofNat_injective
  have sb : Summable (fun n : ℕ => a (n+1)) := (summable_nat_add_iff 1).mpr sa
  have val := sa.tsum_eq_zero_add
  have one : a 0=1 := by simp [a,heatAxis]
  have hd : HasSum (fun n => a n-a (n+1)) 1 := by
    convert sa.hasSum.sub sb.hasSum using 1
    linarith only [val,one]
  have pos (n : ℕ) : 0 ≤ a n-a (n+1) := by
    apply sub_nonneg.mpr; apply exp_le_exp.mpr
    push_cast
    nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) n)]
  have h := hd.int_rec hd
  convert h using 1
  · funext n
    cases n with
    | ofNat n => exact abs_of_nonneg (pos n)
    | negSucc n =>
      change |heatAxis t (Int.negSucc n) - heatAxis t (Int.negSucc n+1)| = a n-a (n+1)
      have left : heatAxis t (Int.negSucc n)=a (n+1) := by
        simp only [heatAxis,a,Int.cast_negSucc,Nat.cast_add,Nat.cast_one,Int.cast_natCast]; congr 2; ring
      have right : heatAxis t (Int.negSucc n+1)=a n := by
        simp only [heatAxis,a,Int.cast_add,Int.cast_negSucc,Int.cast_one,Int.cast_natCast]; push_cast; congr 2; ring
      rw [left,right,abs_sub_comm,abs_of_nonneg (pos n)]
  · norm_num

def variationWeight (t : ℝ) (n : ℤ) : ℝ := (|heatStep t n|+|heatStep t (n-1)|)/2

theorem heat_difference_bound (t : ℝ) (n : ℤ) : |heatDifference t n|≤variationWeight t n := by
  simpa only [heatDifference,variationWeight,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using
    div_le_div_of_nonneg_right ((by simpa only [Real.norm_eq_abs] using norm_sub_le (heatStep t n) (heatStep t (n-1)))) (by norm_num : (0:ℝ)≤2)

theorem variation_sum {t : ℝ} (ht : 0<t) : HasSum (variationWeight t) 2 := by
  have h := heat_step_variation ht
  have shift := ((Equiv.subRight (1:ℤ)).hasSum_iff (f:=fun n : ℤ => |heatStep t n|)).mpr h
  change HasSum (fun n : ℤ => |heatStep t (n-1)|) 2 at shift
  unfold variationWeight
  simpa only [show ((2:ℝ)+2)/2=2 by norm_num] using (h.add shift).div_const 2

theorem heat_cosine_difference {t : ℝ} (ht : 0<t) (h : ℝ) :
    HasSum (fun n : ℤ => heatDifference t n*cos ((n:ℝ)*h))
      ((1-cos h) * ∑' n : ℤ, heatAxis t n*cos ((n:ℝ)*h)) := by
  let g := fun (j n : ℤ) => heatAxis t n*cos (((n+j:ℤ):ℝ)*h)
  have sg (j : ℤ) : Summable (g j) :=
    (axis_summable ht).of_norm_bounded fun n => by
      dsimp only [g]
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤heatAxis t n from (exp_pos _).le)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  let S := fun j => ∑' n : ℤ,g j n
  have shift (j : ℤ) : HasSum (fun n : ℤ => heatAxis t (n-j)*cos ((n:ℝ)*h)) (S j) := by
    have := (Equiv.subRight j).hasSum_iff.mpr (sg j).hasSum
    simpa only [Equiv.subRight_apply,g,sub_add_cancel,S,Function.comp_def] using this
  have pair : S (-1)+S 1=2*cos h*S 0 := by
    dsimp only [S]
    rw [←(sg (-1)).tsum_add (sg 1),←(sg 0).tsum_mul_left]
    apply tsum_congr; intro n
    dsimp only [g]
    rw [add_zero n]
    simp only [Int.cast_add,Int.cast_neg,Int.cast_one,add_mul,neg_one_mul,one_mul,
      cos_add,cos_neg,sin_neg]
    ring
  have plus := shift (-1)
  have minus := shift 1
  have zero : HasSum (fun n : ℤ => heatAxis t n*cos ((n:ℝ)*h)) (S 0) := by simpa only [S,g,add_zero] using (sg 0).hasSum
  convert zero.sub ((plus.add minus).div_const 2) using 1
  · funext n
    simp only [heatDifference,heatStep,sub_neg_eq_add,sub_add_cancel]
    ring
  · rw [show (∑' n : ℤ, heatAxis t n*cos ((n:ℝ)*h))=S 0 by simp only [S,g,add_zero],pair]; ring

end UV.WilsonWiener
