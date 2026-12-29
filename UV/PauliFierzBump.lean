import UV.PauliFierzState

/-! Continuous tests near inverse energy zero. The spectral estimate controls the operator product even if zero is in the continuous spectrum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)

def bump (b t:ℝ):=max 0 (1-|t|/b)

theorem bump_cont (b:ℝ):Continuous (bump b):=by unfold bump;fun_prop

theorem bump_bound {b:ℝ} (h:0<b) (t:ℝ) : ‖bump b t‖≤1 := by
  rw [bump,Real.norm_of_nonneg (le_max_left ..)]
  exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) h.le))

theorem bump_mul {b:ℝ} (h:0<b) (t:ℝ) : ‖bump b t * t‖≤b:=by
  by_cases q:|t|≤b
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bump_bound h t)).trans q
  have p:1≤|t|/b:=(one_le_div h).mpr (le_of_not_ge q)
  rw [bump,max_eq_left (sub_nonpos.mpr p),zero_mul,norm_zero]
  exact h.le

include a
theorem bump_R {b:ℝ} (h:0<b) :
    ‖cfc (bump b) A * A‖≤b:=by
  have c:=cfc_mul (bump b) (id:ℝ→ℝ) A (bump_cont b).continuousOn continuous_id.continuousOn
  rw [cfc_id ℝ A a] at c
  rw [←c]
  exact norm_cfc_le h.le fun t _=>bump_mul h t

theorem bump_apply (w:X) {b:ℝ} (h:0<b):
    ‖cfc (bump b) A u‖≤‖u-A w‖ + b*‖w‖:=by
  let L:=cfc (bump b) A
  have q:‖L‖≤1:=norm_cfc_le zero_le_one fun t _=>bump_bound h t
  calc
    _ = ‖L (u-A w)+(L*A) w‖:=by rw [map_sub,mul_apply,sub_add_cancel]
    _ ≤ _ := (norm_add_le ..).trans (add_le_add
      ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) q))
      (((L*A).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bump_R a h) (norm_nonneg _))))

end UV.PauliFierz.Spectral
