import UV.OpticalEndpointCircleMesh

/-! The continuous version has the exact prescribed Gaussian marginal at every fixed observation, including arbitrary non-dyadic cut times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

open private UV.OpticalPairVolume.locate_cell from UV.NeutralTipPathInterpolation

theorem point (t : unitInterval) : ∀ᵐ z ∂noise,path z t=z (bar (t : ℝ)) := by
  choose k hk b hb e using fun n=> UV.OpticalPairVolume.locate_cell n t
  have err (n : ℕ) : |mesh n (k n)-(t:ℝ)| ≤ (1/2:ℝ)^n := by
    rw [mesh,div_pow,one_pow,show (k n:ℝ)/2^n-(t:ℝ)=((k n:ℝ)-2^n*(t:ℝ))/2^n by field_simp]
    rw [e,sub_add_cancel_left,abs_div,abs_neg,abs_of_nonneg (hb n).1,
      abs_of_pos (by positivity : (0:ℝ)<2^n)]
    exact div_le_div_of_nonneg_right (hb n).2 (by positivity)
  let x (n : ℕ) : unitInterval := ⟨mesh n (k n),by dsimp [mesh]; positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast (hk n).le)⟩
  have xt : Tendsto x atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _=>dist_nonneg) _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
    exact fun n=> by rw [Real.dist_eq];exact err n
  have moment (n : ℕ) := second (x n).property.1 t.property.1
  have good := osAe_square_error_zero noise (fun n z=>z (bar (x n : ℝ))-z (bar (t:ℝ)))
    (fun n=>(moment n).1) (fun n=>(moment n).2.le.trans (err n))
  filter_upwards [good,path_limit] with z hz h
  have e₁ : Tendsto (fun n=>polygon z n (x n)) atTop (𝓝 (path z t)) := (continuous_eval.tendsto (path z,t)).comp (h.prodMk_nhds xt)
  have e₂ : Tendsto (fun n=>z (bar (x n : ℝ))) atTop (𝓝 (z (bar (t:ℝ)))) := by
    simpa only [sub_add_cancel,zero_add] using hz.add_const (z (bar (t:ℝ)))
  exact tendsto_nhds_unique e₁ (e₂.congr fun n=>by
    rw [polygon,neutral_polygon_node n _ _ (hk n).le]
    · rfl
    · change (2:ℝ)^n*(k n/(2:ℝ)^n)=k n
      field_simp)

theorem origin : ∀ᵐ z ∂noise,path z 0=0 := by
  filter_upwards [point 0,sub_eval (bar 0) (bar 0)] with z h hz
  have he : bar 0=0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [←real_inner_self_eq_norm_sq,overlap le_rfl le_rfl,min_self]
  rw [sub_self,sub_self] at hz
  exact h.trans ((congrArg z he).trans hz)

end CircleClock

end UV.OpticalMoment
