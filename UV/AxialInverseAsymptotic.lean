import UV.AxialRelativeLimit

/-! The absolute angular sum diverges. The relative trace is an ordinary nuclear trace in every basis, with its sharp asymptotic. -/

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

open UV.ExpandedRadialOperator UV.ThermalPair.Duhamel


def stretched (d x : ℝ) := exp (-x)*tail ((2*d)⁻¹*x)

theorem large_scale (hd : 0<d) :
    d*F d = (1/10)*∫ x in Ioi (0:ℝ),stretched d x := by
  have h : price d = fun v => stretched d (2*d*v) := by
    funext v
    rw [price,drop,abs_of_pos hd,neg_mul,stretched,inv_mul_cancel_left₀ (by positivity)]
  rw [F,h,integral_comp_mul_left_Ioi (stretched d) 0 (by positivity),mul_zero,smul_eq_mul]
  field_simp
  ring

theorem large_limit : Tendsto (fun d => d*F d) atTop (𝓝 (1/10)) := by
  let U (x : ℝ) := exp (-x)
  have hg : IntegrableOn U (Ioi 0) := by
    simpa [U] using integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0
  have he : (∫ x in Ioi 0,U x)=1 := by
    simpa [U] using integral_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0
  have ht : Tendsto (fun d => ∫ x in Ioi (0:ℝ),stretched d x) atTop (𝓝 1) := by
    rw [←he]
    refine tendsto_integral_filter_of_dominated_convergence U
      (.of_forall fun d => ?_) ?_ hg ?_
    · unfold stretched tail;fun_prop
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0<x at hx
      unfold stretched tail U
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (exp_pos _).le (rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (by positivity)) (by norm_num))
    filter_upwards with x
    have hv := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop
      (by norm_num : (0:ℝ)<2))).mul_const x
    have hc : ContinuousAt tail 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    simpa [Function.comp_def,stretched,U,tail] using
      ((hc.tendsto.comp (by simpa only [zero_mul] using hv :
        Tendsto (fun d => (2*d)⁻¹*x) atTop (𝓝 0))).const_mul (exp (-x)))
  refine (show Tendsto (fun d => (1/10)*∫ x in Ioi (0:ℝ),stretched d x) atTop
    (𝓝 (1/10)) by simpa using ht.const_mul (1/10:ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  exact (large_scale hd).symm

theorem absolute_infinite : ¬Summable (fun j : ℤ => F j) := by
  intro h
  have hh : Summable (fun n : ℕ => F n) := by simpa using h.comp_injective Int.ofNat_injective
  apply Real.not_summable_one_div_natCast
  apply Summable.of_norm_bounded_eventually (hh.mul_left 20)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(large_limit.comp tendsto_natCast_atTop_atTop).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/20<1/10)),eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  change 1/20<(n:ℝ)*F n at hn
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ hp]
  linarith

theorem inverse_cusp {κ : Type*} (B : HilbertBasis κ ℂ Circle) :
    (∀ a : ℝ,|a|≤1/2 →
      (∃ ι : Type,NuclearCost ι (inverse 0-inverse a) (∑' j,|term a j|)) ∧
      HasSum (fun p => ⟪B p,(inverse 0-inverse a) (B p)⟫_ℂ) (↑(difference a):ℂ)) ∧
    Tendsto (fun a => diagonalTrace B (inverse 0-inverse a)/(leading a:ℂ)) (𝓝[≠] 0) (𝓝 1) := by
  constructor
  · intro a ha
    have h := full_relative (difference_split ha).1
    exact ⟨h.1,h.2 B⟩
  have hi := (Complex.continuous_ofReal.tendsto _).comp relative_limit
  rw [Complex.ofReal_one] at hi
  refine hi.congr' ?_
  filter_upwards [small] with a ha
  change (↑(difference a/leading a):ℂ)=_
  rw [Complex.ofReal_div,diagonalTrace,←show relativeInverse a=inverse 0-inverse a from rfl,((full_relative (difference_split ha.2).1).2 B).tsum_eq]

end UV.AxialGreen
