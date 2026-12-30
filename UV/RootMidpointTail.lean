import UV.VerifyVisitCodimension
import UV.GeneralRadialGaussian
import UV.ExponentialTail

/-! Tail of the two-link midpoint in arbitrary positive codimension.
The event is closed, including its boundary sphere. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.RootVisits

def cut (z u : ℝ) := if z ≤ u then exp (-u) else 0

theorem gamma_cut {z : ℝ} (hz : 0 ≤ z) (a : ℝ) :
    (∫ u in Ioi (0:ℝ), u^(a-1)*cut z u) = upperIncompleteGamma a z := by
  have h : (fun u : ℝ => u^(a-1)*cut z u) =
      (Ici z).indicator (fun u : ℝ => u^(a-1)*exp (-u)) := by
    funext u
    simp [cut,indicator,mul_ite]
  rw [h,setIntegral_indicator measurableSet_Ici,upperIncompleteGamma]
  rcases hz.eq_or_lt with e|e
  · subst z
    rw [inter_eq_left.mpr Ioi_subset_Ici_self]
  rw [inter_eq_right.mpr (Ici_subset_Ioi.mpr e),integral_Ici_eq_integral_Ioi]

theorem scaled_gamma {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) (a : ℝ) :
    (∫ u in Ioi (0:ℝ), u^(a-1)*cut z (u/t)) = t^a*upperIncompleteGamma a z := by
  have e := integral_comp_mul_left_Ioi (fun u => u^(a-1)*cut z (u/t)) 0 ht
  simp only [mul_zero,smul_eq_mul,mul_div_cancel_left₀ _ ht.ne'] at e
  have h : (∫ x in Ioi (0:ℝ), (t*x)^(a-1)*cut z x) =
      t^(a-1) * upperIncompleteGamma a z := by
    rw [←gamma_cut hz,←integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mul_rpow ht.le (le_of_lt hx),mul_assoc]
  rw [h,rpow_sub ht,rpow_one] at e
  rw [inv_mul_eq_div,div_mul_eq_mul_div] at e
  exact (div_left_inj' ht.ne').mp e.symm

theorem midpoint_radial {n : ℕ} (hn : 0 < n) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    (∫ r in Ioi (0:ℝ), r^(n-1)*cut z (r^2/t)) =
    t^((n:ℝ)/2)*upperIncompleteGamma ((n:ℝ)/2) z / 2 := by
  have e := integral_comp_rpow_Ioi_of_pos
    (g:=fun u : ℝ => u^((n:ℝ)/2-1)*cut z (u/t)) (by norm_num : (0:ℝ)<2)
  norm_num only [rpow_two,rpow_one,smul_eq_mul] at e
  rw [scaled_gamma hz ht] at e
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),←e,←integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h : r^(n-1) = r*(r^2)^((n:ℝ)/2-1) := by
    have hp : 0 < r := hr
    rw [←rpow_natCast r (n-1),Nat.cast_sub hn,Nat.cast_one,←rpow_natCast_mul hp.le 2,
      show (n:ℝ)-1=1+↑(2:ℕ)*((n:ℝ)/2-1) by push_cast;ring,rpow_add hp,rpow_one]
  rw [h]
  ring

def probability (n : ℕ) (t z : ℝ) :=
  ∫ y : EuclideanSpace ℝ (Fin n), (π*t)^(-(n:ℝ)/2) * cut z (‖y‖^2/t)

theorem midpoint_tail {n : ℕ} (hn : 0 < n) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    probability n t z = upperIncompleteGamma ((n:ℝ)/2) z / Gamma ((n:ℝ)/2) := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hnR := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have hsqrt : (√π) ^ n = π ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), hsqrt]
  rw [probability,integral_const_mul,integral_fun_norm_addHaar (E:=EuclideanSpace ℝ (Fin n)) volume
    (fun r => cut z (r^2/t))]
  simp only [finrank_euclideanSpace,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul]
  rw [hball, Gamma_add_one (by positivity),midpoint_radial hn hz ht,
    neg_div,rpow_neg (by positivity),mul_rpow pi_pos.le ht.le]
  field_simp

end UV.RootVisits
