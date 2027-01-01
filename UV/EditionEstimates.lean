import UV.VisitElimination
import UV.ManuscriptReviewNovInfiniteArrows
import UV.MixedSpatialMoment
import UV.OppositeInterpolation

/-! Explicit intermediate inequalities for the revised manuscript.
The Schur estimate retains the exact fraction before contraction.
The radial comparison includes the boundary of the short-duration region.
-/

noncomputable section

namespace UV.VisitCycle

variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  [DecidableEq V] {v : V} {S : Finset V} {A : Table H} {r : ℝ}

/-- The row sum after eliminating slot v, including the intermediate ratio. -/
theorem Rows.fraction (h : Rows A (insert v S) r) (hv : v ∉ S) (small : r < 1) (i : V) :
    (∑ j ∈ S, ‖VisitCycle.step A v i j‖) ≤
      r - ‖A i v‖ + ‖A i v‖ * ((r - ‖A v v‖) / (1 - ‖A v v‖)) ∧
    r - ‖A i v‖ + ‖A i v‖ * ((r - ‖A v v‖) / (1 - ‖A v v‖)) ≤ r := by
  have p := (h.entry (Finset.mem_insert_self ..) v).trans_lt small
  have t := sub_pos.mpr p
  have e : ‖solve (A v v)‖ * ∑ j ∈ S, ‖A v j‖ ≤ (r - ‖A v v‖) / (1 - ‖A v v‖) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul (solve_bound p le_rfl) (by linarith only [h.rest hv v])
      (by positivity) (by positivity)
  constructor
  · calc
      _ ≤ ∑ j ∈ S, (‖A i j‖ + ‖A i v‖ * (‖solve (A v v)‖ * ‖A v j‖)) := by
        apply Finset.sum_le_sum
        intro j _
        unfold VisitCycle.step
        apply (norm_add_le ..).trans
        exact add_le_add le_rfl (((A i v).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left ((solve (A v v)).opNorm_comp_le _) (norm_nonneg _)))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
        exact add_le_add (by linarith only [h.rest hv i]) (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  · have a : (r - ‖A v v‖) / (1 - ‖A v v‖) ≤ 1 := (div_le_one t).mpr (by linarith)
    linarith only [mul_le_of_le_one_right (norm_nonneg (A i v)) a]

end UV.VisitCycle

namespace UV.CountableVisitArrows

/-- The finite sections are strictly positive at every finite stage. -/
theorem section_bounds (N : ℕ) :
    0 < (sectionPivot N).det ∧
    (sectionPivot N).det = ∏ n ∈ Finset.range N, (1 - coefficient n) ^ (2 ^ n) ∧
    (sectionPivot N).det ≤ Real.exp (-(N:ℝ)/4) := by
  have pos (n : ℕ) : 0 < 1 - coefficient n := by
    have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h
    rw [one_div,one_div] at u
    unfold coefficient
    linarith
  have shell (n : ℕ) : (1 - coefficient n) ^ (2 ^ n) ≤ Real.exp (-(1/4)) := by
    calc
      _ ≤ (Real.exp (-coefficient n)) ^ (2 ^ n) :=
        pow_le_pow_left₀ (pos n).le
          (by linarith only [Real.add_one_le_exp (-coefficient n)]) _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp [coefficient]
        field_simp
  rw [sectionPivot, Matrix.det_diagonal, Fintype.prod_sigma]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine ⟨Finset.prod_pos (fun i _ => pow_pos (pos i.val) _), ?_, ?_⟩
  · exact Fin.prod_univ_eq_prod_range (fun n => (1 - coefficient n) ^ (2 ^ n)) N
  · calc
      _ ≤ ∏ _ : Fin N, Real.exp (-(1/4)) :=
        Finset.prod_le_prod (fun i _ => (pow_pos (pos i.val) _).le) (fun i _ => shell i.val)
      _ = _ := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
        congr 1
        ring

end UV.CountableVisitArrows

namespace UV.MixedReturn

open Real Set UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ChargedBridge UV.NeutralGaussian

/-- The minimum itself fits the common envelope. -/
theorem row_minimum {j : AngularCharge} (b : ChargedBasis j) {u x : ℝ}
    (hu : 0<u) (hx : x ∈ Ioc (0:ℝ) 1) :
    let s := survival (data b) u x
    rowMoment b u x ≤ min s (2*x^2*s + 4*u) ∧
    min s (2*x^2*s + 4*u) ≤ 6144*x^2*env u x := by
  dsimp only
  rw [mul_comm (2*x^2)]
  refine ⟨le_min (norm_row_le b hu hx) (norm_row_displacement b hu hx), ?_⟩
  have hh : u≤2*u := by linarith
  have h0 := env_pos u x
  by_cases h : x^4≤2*u
  · exact (min_le_left ..).trans ((tiny_survival b hu hx hh h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx.1.le hx.2 (by decide)) (by norm_num)) h0.le))
  rcases le_total (env u x) (x^2) with he|he
  · refine (min_le_left ..).trans ((survival_env_one b hu hx hh).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg x]) h0.le
  apply (min_le_right ..).trans
  nlinarith only [mul_le_mul_of_nonneg_left (survival_env_lin b hu hx hh) (sq_nonneg x),
    mul_le_mul_of_nonneg_left he (sq_nonneg x),not_le.mp h,hu]

end UV.MixedReturn

namespace UV.OppositeShifts
open Real UV.MixedReturn

/-- The charge trade holds also on u = r^8. -/
theorem distribute_closed {k l u t r : ℝ} (P : ℝ) (hk : 0<k) (hk1 : k<1) (hl : 0<l)
    (hu : 0<u) (ht : 0<t) (hr : 0<r) (hur : u≤r^8) :
    1/√t * (r^(-P)*ret t r) ≤ t^(-(1/2+2*k))*u^(-l)*r^(8*l+4*k-P) := by
  have a : 1 ≤ u^(-l)*r^(8*l) := by
    rw [rpow_neg hu.le,show 8*l = (↑(8:ℕ):ℝ)*l by norm_num, rpow_natCast_mul hr.le]
    exact (one_le_inv_mul₀ (by positivity)).mpr (rpow_le_rpow hu.le hur hl.le)
  have h := mul_le_mul a (retain hk hk1 hr ht) (ret_pos ht hr).le (by positivity)
  rw [one_mul] at h
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))
  rw [sqrt_eq_rpow, one_div,←rpow_neg ht.le,neg_add,rpow_add ht, sub_eq_add_neg,
    rpow_add hr,rpow_add hr]
  exact le_of_eq (by ac_rfl)

end UV.OppositeShifts
