import UV.AxialSurfaceLimit

/-! At fixed positive heat time the zero harmonic alone loses at least c times the absolute shift. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

variable {α β : Type} {a : ℝ}


theorem neutral_upper (B : Channel 0) (ht : 0<t) (hb : b≠0) (i : B.index) :
    pair t 0 b ≤ -|b| * (slope t (B.eigenvalue i)*(surface 0 b (B.basis i)/ |b|)^2) +
      bendBudget t*(2*(F 0-F b)^2) := by
  classical
  let p := -|b| * (slope t (B.eigenvalue i)*(surface 0 b (B.basis i)/ |b|)^2)
  have he (j) : linear B t b j ≤ if j=i then p else 0 := by
    have h := (slope_pos ht (eigen_pos B j)).le
    have hc (a : ℝ) : change a 0 (B.basis j) ≤ 0 := change_order (by simp) _
    rw [linear,zero_sub,zero_sub,neg_neg]
    split
    next hj =>
      subst j
      refine (mul_le_mul_of_nonneg_left (add_le_add (hc _) (neutral_column (B.basis i) hb)) h).trans_eq ?_
      unfold p
      ring
    exact mul_nonpos_of_nonneg_of_nonpos h (add_nonpos (hc _) (hc _))
  simpa only [zero_sub,F_even,neg_neg,←two_mul] using
    heat_pair_upper B ht (hasSum_ite_eq i p) he

theorem neutral_drop (ht : 0<t) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ b : ℝ in 𝓝[≠] 0,pair t 0 b ≤ -c* |b| := by
  let B := shiftBasis 0
  obtain ⟨i,hi⟩ := active_index B
  let v := slope t (B.eigenvalue i)
  let u := witness (B.basis i)/B.eigenvalue i
  have hv : 0<v := slope_pos ht (eigen_pos B i)
  have hu : u≠0 := div_ne_zero hi (eigen_pos B i).ne'
  have hp : 0<v*u^2 := mul_pos hv (sq_pos_of_ne_zero hu)
  refine ⟨v*u^2/2,by positivity,?_⟩
  have h := (((surface_deriv B i).pow 2).const_mul (-v)).add
    (loss_sq_small.const_mul (2*bendBudget t))
  have hh : -v*u^2+2*bendBudget t*0 < -(v*u^2/2) := by linarith
  filter_upwards [small,h.eventually (gt_mem_nhds hh)] with b hb hk
  have hb' := abs_pos.mpr hb.1
  refine (neutral_upper B ht hb.1 i).trans ?_
  change -v*(surface 0 b (B.basis i)/ |b|)^2+2*bendBudget t*((F 0-F b)^2/ |b|)<_ at hk
  have hi' := mul_lt_mul_of_pos_right hk hb'
  rw [add_mul,mul_assoc (2*bendBudget t),div_mul_cancel₀ _ hb'.ne'] at hi'
  unfold v at *
  linarith only [hi']

end UV.AxialGreen
