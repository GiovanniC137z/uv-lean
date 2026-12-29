import UV.PhotonLimitLaw

/-! Summably accurate approximations in the mean-square space give pointwise convergence almost surely, for any fixed index. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
variable (D:Law)


theorem expected_distance (u v:D.H):
    (∫⁻ x,edist (u x) (v x) ∂D.μ)≤edist u v:=by
  rw [edist_eq_enorm_sub,Lp.enorm_def]
  apply le_trans _ (eLpNorm_le_eLpNorm_of_exponent_le (p:=1) (by norm_num)
    (Lp.stronglyMeasurable (u-v)).aestronglyMeasurable)
  rw [eLpNorm_one_eq_lintegral_enorm]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x h
  rw [edist_eq_enorm_sub,h]
  rfl

theorem rapid (u:ℕ→D.H) (v:D.H) (h:∀ n,dist v (u n)<(1/2:ℝ)^n):
    ∀ᵐ x ∂D.μ,Tendsto (fun n=>u n x) atTop (𝓝 (v x)):=by
  let d (n:ℕ) (x:D.Ω):=edist (u n x) (v x)
  have m (n:ℕ):Measurable (d n):=
    (Lp.stronglyMeasurable (u n)).measurable.edist (Lp.stronglyMeasurable v).measurable
  have i:(∫⁻ x,∑' n,d n x ∂D.μ)≠⊤:=by
    rw [lintegral_tsum (fun n=>(m n).aemeasurable)]
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g:=fun n=>ENNReal.ofReal ((1/2:ℝ)^n))
      (fun n=>(D.expected_distance (u n) v).trans ?_)) ?_
    · rw [edist_comm,edist_dist]
      exact ENNReal.ofReal_le_ofReal (h n).le
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum m) i] with x b
  have e:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (f:=fun n=>d n x) b.ne)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def,d,←dist_edist,ENNReal.toReal_zero] using e

end Law
end UV.PhotonLimit
