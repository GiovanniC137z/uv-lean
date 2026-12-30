import UV.PhotonRareNormal

/-! The calibrated scalar response in the actual whitened photon block.
The tensor is evaluated on the photon variable itself before integration. -/
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace UV.PhotonRare

variable {d : ℕ} {R c : ℝ}

def P (R c : ℝ) (y : Block d) := ⟪y,L (white d) (d:ℝ) R c y y⟫

theorem weight_finite (d : ℕ) (R c : ℝ) :
    Integrable (h (white d) (d:ℝ) R c) (white d) := by
  let A := {y : Block d | R < ‖y‖^2}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (measurable_id'.norm.pow_const 2)
  have hi := (integrable_const (μ:=white d) (2*(d:ℝ)*c)).indicator ha
  simpa only [h,Set.indicator,A,Set.mem_setOf_eq] using
    hi.div_const (∫ z,tail (d:ℝ) R z ∂white d)

theorem calibration (hd : 2≤d) (hR : (d:ℝ)+3<R) (c : ℝ) :
    Integrable (fun y => (‖y‖^2-(d:ℝ))*P R c y) (white d) ∧
    (∫ y,(‖y‖^2-(d:ℝ))*P R c y ∂white d) = 2*(d:ℝ)*c := by
  obtain ⟨hi,hp⟩ := normalization hd hR
  let Q := ∫ z,tail (d:ℝ) R z ∂white d
  have he : (fun y : Block d => (‖y‖^2-(d:ℝ))*P R c y) =
      fun y : Block d => (2*(d:ℝ)*c/Q)*tail (d:ℝ) R y := by
    funext y
    rw [P,quadratic]
    unfold tail h Q
    split <;> ring
  rw [he,integral_const_mul]
  exact ⟨hi.const_mul _,div_mul_cancel₀ _ hp.ne'⟩

theorem average_bound (hd : 2≤d) (hR : (d:ℝ)+3<R) (hc : 0<c) :
    Integrable (P R c) (white d) ∧
    0<(∫ y,P R c y ∂white d) ∧
    (∫ y,P R c y ∂white d) ≤ 2*(d:ℝ)*c/(R-d) := by
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  obtain ⟨hi,he⟩ := calibration hd hR c
  obtain ⟨hn,_,_⟩ := positive (white d) hd' hR hc
  have hrd : 0<R-(d:ℝ) := by linarith
  have hp : 0 ≤ (P R c : Block d → ℝ) := by
    intro y
    rw [P,quadratic]
    exact mul_nonneg (sq_nonneg _) (hn _)
  have hb (y : Block d) :
      P R c y ≤ ((‖y‖^2-(d:ℝ))*P R c y)/(R-d) := by
    by_cases hy : R<‖y‖^2
    · rw [le_div_iff₀ hrd,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (hp y)
    · simp [P,quadratic,h,hy]
  have hP : Integrable (P R c) (white d) := by
    refine (hi.div_const (R-d)).mono' ?_ ?_
    · have hh := weight_finite d R c
      have eq : (P R c : Block d → ℝ) =
          fun y => ‖y‖^2*h (white d) (d:ℝ) R c y := funext (quadratic _ _ _ _)
      rw [eq]
      exact (by fun_prop : AEStronglyMeasurable (fun y : Block d => ‖y‖^2) (white d)).mul
        hh.aestronglyMeasurable
    · filter_upwards with y
      rw [norm_of_nonneg (hp y)]
      exact hb _
  refine ⟨hP,?_,(integral_mono hP (hi.div_const _) hb).trans_eq ?_⟩
  · by_contra! h0
    have hz := (integral_eq_zero_iff_of_nonneg hp hP).mp
      (le_antisymm h0 (integral_nonneg hp))
    have hzz : (∫ y,(‖y‖^2-(d:ℝ))*P R c y ∂white d) = 0 := by
      rw [←integral_zero (μ:=white d) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      change P R c y=0 at hy
      rw [hy,mul_zero]
    have hdp : (0:ℝ)<d := by linarith
    rw [he] at hzz
    exact (show (0:ℝ)<2*d*c by positivity).ne' hzz
  · rw [integral_div,he]

end UV.PhotonRare
