import UV.RegularOpticalScale
import UV.OpticalIntegral

noncomputable section
open Real Set MeasureTheory
namespace UV.OpticalCollar
variable {b k l L : ℝ} {P Q D h v : ℝ → ℝ}


theorem flux_bounds {m M : ℝ} (hB : ∀ r∈Ioo 0 b,m≤Q r ∧ Q r≤M)
    (hh : ContinuousOn h (Icc 0 b)) (hn : ∀ r∈Ioo 0 b,0≤h r)
    (iv : ∀ x y : ℝ,0<x → x<y → y<b →
      IntervalIntegrable (fun r => Q r*k^2*h r) volume x y ∧ v y-v x = ∫ r in x..y,Q r*k^2*h r)
    (x y : ℝ) (hx : 0<x) (hxy : x<y) (hy : y<b) :
    v y-v x ≤ (∫ r in x..y,M*k^2*h r) ∧ -v y- -v x ≤ ∫ r in x..y,m*k^2*(-h r) := by
  obtain ⟨hi,e⟩ := iv x y hx hxy hy
  have sub : Icc x y ⊆ Ioo 0 b := fun _ hr => ⟨hx.trans_le hr.1,hr.2.trans_lt hy⟩
  have fi (a : ℝ) : IntervalIntegrable (fun r => a*k^2*h r) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy.le]
    exact continuousOn_const.mul (hh.mono (sub.trans Ioo_subset_Icc_self))
  rw [show -v y- -v x= -(v y-v x) by ring,e]
  simp_rw [mul_neg,intervalIntegral.integral_neg,neg_le_neg_iff]
  exact ⟨intervalIntegral.integral_mono_on hxy.le hi (fi M) (fun r hr =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB r (sub hr)).2 (sq_nonneg _))
      (hn r (sub hr))),
    intervalIntegral.integral_mono_on hxy.le (fi m) hi (fun r hr =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB r (sub hr)).1 (sq_nonneg _))
      (hn r (sub hr)))⟩

end UV.OpticalCollar
