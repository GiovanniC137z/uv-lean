import UV.ForwardA4Density
import UV.ContinueWilsonShellLaw
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Integrating out the independent duration directly from the normalized A4 ball. -/
noncomputable section
namespace UV.ForwardDensity
open MeasureTheory MeasureTheory.Measure Real Set Metric
variable {n : ℕ}

theorem radial (hn : 1≤n) (h : ℝ → ℝ) :
    (∫ y, h ‖y‖ ∂wilsonBallMeasure (Fin n)) =
    ∫ t in Ioo (0:ℝ) 1, (n:ℝ)*t^((n:ℝ)-1)*h t := by
  letI : NeZero n := ⟨by omega⟩
  let B := ball (0 : WilsonBallSpace (Fin n)) 1
  have hm : 0<(volume B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  have he : B.indicator (fun y => h ‖y‖) = fun y => (Iio (1:ℝ)).indicator h ‖y‖ := by
    ext y
    simp [B,indicator,mem_ball]
  rw [wilsonBallMeasure,ProbabilityTheory.cond,integral_smul_measure,
    ←integral_indicator measurableSet_ball,he,
    integral_fun_norm_addHaar volume ((Iio (1:ℝ)).indicator h)]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,ENNReal.toReal_inv]
  have ha : (fun r : ℝ => r^(n-1)*(Iio (1:ℝ)).indicator h r) =
      (Iio (1:ℝ)).indicator (fun r => r^(n-1)*h r) := by
    ext r
    simp [indicator]
  rw [ha,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
  simp_rw [←rpow_natCast _ (n-1),Nat.cast_sub hn,Nat.cast_one]
  simp_rw [mul_assoc (n:ℝ)]
  rw [integral_const_mul]
  change (volume B).toReal⁻¹*((n:ℝ)*((volume B).toReal*_)) = _
  field_simp

theorem pushforward (hn : 3≤n)
    (g : V → ℝ) (hm : Measurable g) (hi : Integrable g)
    (hp : ∀ y,0≤g y) (h : ℝ × V → ℝ) (mh : Measurable h)
    (bh : ∀ x, ‖h x‖≤1) :
    (∫ tx,f n g tx*h tx ∂law) =
    ∫ y,(∫ Y,g Y*h (‖y‖,‖y‖ • Y)) ∂wilsonBallMeasure (Fin n) := by
  rw [(density hn hm hi hp h mh bh).2]
  exact (radial (n:=n) (by omega) (fun t => ∫ Y,g Y*h (t,t • Y))).symm

theorem bounded_marginal (hn : 3≤n)
    (g : V → ℝ) (hm : Measurable g) (hi : Integrable g)
    (hp : ∀ y,0≤g y) {B : ℝ} (hb : ∀ y,g y≤B) :
    Integrable (fun tx => f n g tx^2) law ∧
    (∫ tx, f n g tx^2 ∂law) = (n:ℝ)^2/(2*n-4)*(∫ y,g y^2) := by
  refine norm_square hn hm ((hi.const_mul B).mono'
    (by apply Measurable.aestronglyMeasurable;fun_prop) ?_)
  filter_upwards with x
  rw [norm_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hb _) (hp _)

end UV.ForwardDensity
