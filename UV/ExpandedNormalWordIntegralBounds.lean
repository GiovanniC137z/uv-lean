import UV.ExpandedNormalWordIntegralBoxes

/-! Two-sided, uniform estimates of the actual continuous block kernel on
every dyadic box, including the exact box-volume normalization. -/

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace UV.ExpandedNormalWord

variable {B E : Type*} [Fintype B] [Fintype E]

def lowerBoxConstant (d : B → ℝ) : ℝ := ∏ v, (2 : ℝ) ^ (-|d v - 1|)

def upperBoxConstant (d : B → ℝ) (edgeCount : ℕ) : ℝ :=
  (∏ v, (2 : ℝ) ^ |d v - 1|) * (2 : ℝ) ^ edgeCount

def baseKernel (d : B → ℝ) (src dst : E → B) (k : B → ℕ) : ℝ :=
  blockKernel d src dst (fun v => (2 : ℝ) ^ k v)

theorem lowerBoxConstant_pos (d : B → ℝ) : 0 < lowerBoxConstant d := by
  exact Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by norm_num) _

theorem upperBoxConstant_pos (d : B → ℝ) (n : ℕ) : 0 < upperBoxConstant d n := by
  exact mul_pos (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
    (pow_pos (by norm_num) _)

theorem baseKernel_pos (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    0 < baseKernel d src dst k := by
  apply blockKernel_pos_on_domain
  exact mem_blockDomain.mpr fun _ => one_le_pow₀ (by norm_num)

theorem min_scaled_upper (a b x y : ℝ) (hx : x ≤ 2 * a) (hy : y ≤ 2 * b) :
    min x y ≤ 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact (min_le_left x y).trans hx
  · rw [min_eq_right h]
    exact (min_le_right x y).trans hy

theorem blockKernel_dyadicBox_bounds (d : B → ℝ) (src dst : E → B)
    (k : B → ℕ) {x : B → ℝ} (hx : x ∈ dyadicBox k) :
    lowerBoxConstant d * baseKernel d src dst k ≤ blockKernel d src dst x ∧
      blockKernel d src dst x ≤ upperBoxConstant d (Fintype.card E) * baseKernel d src dst k := by
  classical
  have hpow (v : B) : 0 < (2 : ℝ) ^ k v := pow_pos (by norm_num) _
  have hxp (v : B) := dyadicBox_coordinate_pos hx v
  have hhi (v : B) : x v ≤ 2 * (2 : ℝ) ^ k v := by
    simpa only [pow_succ, mul_comm] using (mem_dyadicBox.mp hx v).2.le
  have hcoord (v : B) := rpow_dyadic_comparison (d v - 1) ((2 : ℝ) ^ k v)
    (x v) (hpow v) (mem_dyadicBox.mp hx v).1 (hhi v)
  have hcoordL : lowerBoxConstant d * (∏ v, ((2 : ℝ) ^ k v) ^ (d v - 1)) ≤
      ∏ v, x v ^ (d v - 1) := by
    rw [lowerBoxConstant, ←Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun v _ => mul_nonneg
      (Real.rpow_pos_of_pos (by norm_num) _).le (Real.rpow_pos_of_pos (hpow v) _).le)
      (fun v _ => (hcoord v).1)
  have hcoordU : (∏ v, x v ^ (d v - 1)) ≤
      (∏ v, (2 : ℝ) ^ |d v - 1|) * (∏ v, ((2 : ℝ) ^ k v) ^ (d v - 1)) := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun v _ => (Real.rpow_pos_of_pos (hxp v) _).le)
      (fun v _ => (hcoord v).2)
  have hedgeL : (∏ e, min ((2 : ℝ) ^ k (src e)) ((2 : ℝ) ^ k (dst e))) ≤
      ∏ e, min (x (src e)) (x (dst e)) := by
    exact Finset.prod_le_prod (fun e _ => (lt_min (hpow _) (hpow _)).le)
      (fun e _ => min_le_min (mem_dyadicBox.mp hx (src e)).1
        (mem_dyadicBox.mp hx (dst e)).1)
  have hedgeU : (∏ e, min (x (src e)) (x (dst e))) ≤
      (2 : ℝ) ^ Fintype.card E *
        ∏ e, min ((2 : ℝ) ^ k (src e)) ((2 : ℝ) ^ k (dst e)) := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset E))
      (fun e _ => (lt_min (hxp (src e)) (hxp (dst e))).le)
      (fun e _ => min_scaled_upper _ _ _ _ (hhi (src e)) (hhi (dst e)))
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h
  constructor
  · calc
      _ = (lowerBoxConstant d * (∏ v, ((2 : ℝ) ^ k v) ^ (d v - 1))) *
          (∏ e, min ((2 : ℝ) ^ k (src e)) ((2 : ℝ) ^ k (dst e))) := by
        unfold baseKernel blockKernel
        ring
      _ ≤ (∏ v, x v ^ (d v - 1)) * ∏ e, min (x (src e)) (x (dst e)) :=
        mul_le_mul hcoordL hedgeL (Finset.prod_nonneg fun _ _ => (lt_min (hpow _) (hpow _)).le)
          (Finset.prod_nonneg fun _ _ => (Real.rpow_pos_of_pos (hxp _) _).le)
      _ = _ := rfl
  · calc
      _ = (∏ v, x v ^ (d v - 1)) * ∏ e, min (x (src e)) (x (dst e)) := rfl
      _ ≤ ((∏ v, (2 : ℝ) ^ |d v - 1|) * (∏ v, ((2 : ℝ) ^ k v) ^ (d v - 1))) *
          ((2 : ℝ) ^ Fintype.card E *
            ∏ e, min ((2 : ℝ) ^ k (src e)) ((2 : ℝ) ^ k (dst e))) :=
        mul_le_mul hcoordU hedgeU (Finset.prod_nonneg fun _ _ => (lt_min (hxp _) (hxp _)).le)
          (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.rpow_pos_of_pos (by norm_num) _).le)
            (Finset.prod_nonneg fun _ _ => (Real.rpow_pos_of_pos (hpow _) _).le))
      _ = _ := by unfold upperBoxConstant baseKernel blockKernel; ring

theorem boxVolume_mul_baseKernel (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    boxVolume k * baseKernel d src dst k = dyadicWeight d src dst k := by
  have hv (v : B) : (2 : ℝ) ^ k v * ((2 : ℝ) ^ k v) ^ (d v - 1) =
      (2 : ℝ) ^ ((k v : ℝ) * d v) := by
    calc
      _ = ((2 : ℝ) ^ k v) ^ (1 + (d v - 1)) := by
        rw [Real.rpow_add (pow_pos (by norm_num) _), Real.rpow_one]
      _ = ((2 : ℝ) ^ k v) ^ d v := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have he (e : E) : min ((2 : ℝ) ^ k (src e)) ((2 : ℝ) ^ k (dst e)) =
      (2 : ℝ) ^ (((min (k (src e)) (k (dst e)) : ℕ) : ℝ)) := by
    rw [dyadic_min, Real.rpow_natCast]
  unfold boxVolume baseKernel blockKernel dyadicWeight exponent
  calc
    _ = (∏ v, (2 : ℝ) ^ k v * ((2 : ℝ) ^ k v) ^ (d v - 1)) *
        ∏ e, min ((2 : ℝ) ^ k (src e)) ((2 : ℝ) ^ k (dst e)) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = (∏ v, (2 : ℝ) ^ ((k v : ℝ) * d v)) *
        ∏ e, (2 : ℝ) ^ (((min (k (src e)) (k (dst e)) : ℕ) : ℝ)) := by
      simp_rw [hv, he]
    _ = (2 : ℝ) ^ ((∑ v, (k v : ℝ) * d v) +
        ∑ e, ((min (k (src e)) (k (dst e)) : ℕ) : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_sum_of_pos (by norm_num),
        Real.rpow_sum_of_pos (by norm_num)]
    _ = _ := by simp only [mul_comm]

end UV.ExpandedNormalWord
