import UV.OpticalEndpointGapEnvelope

/-! The dyadic Hölder constant has a square-exponential moment for the neutral law. The power series is summed with an explicit geometric tail. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

variable {T:ℝ}
theorem rough_power (ht:0<T) (m:ℕ) :
    Integrable (fun p=>rough p ^(2*m)) (neutralContinuousRadialLaw ht) := by
  letI := neutral_continuous_radial_probability ht
  obtain ⟨_,_,b⟩:=envelope_estimate ht
  have i := integrable_toReal_of_lintegral_ne_top ((envelope_m.pow_const
    (2*(m+6))).aemeasurable) ((b (m+6) (by omega)).trans_lt ENNReal.ofReal_lt_top).ne
  refine ((integrable_const (1:ℝ)).add i).mono' (rough_m.pow_const _).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (pow_nonneg (rough_nn _) _),Pi.add_apply,ENNReal.toReal_pow]
  rcases le_total (rough p) 1 with h|h
  · exact (pow_le_one₀ (rough_nn p) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h (show 2*m≤2*(m+6) by omega)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem finite_tail (g:ℕ→ℝ≥0∞) (gi:∀ m,g m<⊤) {C:ℝ} (h:0≤C)
    (tail:∀ m:ℕ,6≤m → g m≤ENNReal.ofReal (C*(1/2:ℝ)^m)) : ∑' m:ℕ,g m≠⊤ := by
  have e:=Summable.sum_add_tsum_nat_add' (f:=g) (k:=6) ENNReal.summable
  refine ne_of_eq_of_ne e.symm (ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr
    (fun m _=>gi m)).ne,?_⟩)
  have u:=ENNReal.tsum_le_tsum (fun m=>tail (m+6) (by omega))
  refine (u.trans_lt ?_).ne
  have l:=((summable_nat_add_iff (f:=fun n:ℕ=>C*(1/2:ℝ)^n) 6).mpr
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).summable.mul_left C))
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) l).symm.trans_lt ENNReal.ofReal_lt_top

theorem rough_gaussian (ht:0<T) :
    ∃ a:ℝ,0<a ∧ Integrable (fun p=>exp (a*rough p^2)) (neutralContinuousRadialLaw ht) := by
  let μ:=neutralContinuousRadialLaw ht
  obtain ⟨C,h,b⟩:=envelope_estimate ht
  let a:ℝ:=(1/2)/(T*exp 36)
  have ha:0<a:=by unfold a;positivity
  refine ⟨a,ha,(lintegral_ofReal_ne_top_iff_integrable
    (measurable_const.mul (rough_m.pow_const (2:ℕ))).exp.aestronglyMeasurable
      (ae_of_all _ fun _=>exp_nonneg _)).mp ?_⟩
  let f (m:ℕ) (p:RadialHistory T):=(a*rough p^2)^m/(m.factorial:ℝ)
  have z (m:ℕ) : Measurable (f m) := by
    exact ((measurable_const.mul (rough_m.pow_const (2:ℕ))).pow_const m).div_const _
  have nn (m:ℕ) (p:RadialHistory T) : 0≤f m p := by unfold f;positivity
  have r (m:ℕ) (p:RadialHistory T) :
      f m p=a^m/(m.factorial:ℝ)*rough p^(2*m) := by unfold f;rw [mul_pow,pow_mul];ring
  let g (m:ℕ):=∫⁻ p,ENNReal.ofReal (f m p) ∂μ
  have gi (m:ℕ) : g m<⊤ := by
    have i : Integrable (f m) μ := by
      rw [show f m=fun p=>a^m/(m.factorial:ℝ)*rough p^(2*m) from funext (r m)]
      exact (rough_power ht m).const_mul _
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      (z m).aestronglyMeasurable (ae_of_all _ (nn m))).mpr i)
  have tail (m:ℕ) (hm:6≤m) : g m≤ENNReal.ofReal (C*(1/2:ℝ)^m) := by
    have d : 0≤a^m/(m.factorial:ℝ):=by positivity
    have y (p:RadialHistory T) :
        ENNReal.ofReal (f m p)≤ENNReal.ofReal (a^m/(m.factorial:ℝ))*envelope p^(2*m) := by
      rw [r,ENNReal.ofReal_mul d,ENNReal.ofReal_pow (rough_nn _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' ENNReal.ofReal_toReal_le _) bot_le
    refine (lintegral_mono (μ:=μ) y).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left (b m hm) (show 0≤ENNReal.ofReal (a^m/(m.factorial:ℝ)) from bot_le)).trans_eq ?_
    rw [←ENNReal.ofReal_mul d,
      show C*(1/2:ℝ)^m=C*(a*(T*exp 36))^m by unfold a;rw [div_mul_cancel₀ _ (by positivity)],
      mul_pow a]
    apply congrArg ENNReal.ofReal;field_simp
  have s (p:RadialHistory T) : ENNReal.ofReal (exp (a*rough p^2))=
      ∑' m:ℕ,ENNReal.ofReal (f m p) := by
    rw [congrFun Real.exp_eq_exp_ℝ (a*rough p^2),congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) (a*rough p^2)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun m=>nn m p) (Real.summable_pow_div_factorial _)
  change (∫⁻ p, ENNReal.ofReal (exp (a*rough p^2)) ∂μ)≠⊤
  simp_rw [s]
  rw [lintegral_tsum (f:=fun m p=>ENNReal.ofReal (f m p)) (fun m=>(z m).ennreal_ofReal.aemeasurable)]
  change (∑' m:ℕ,g m)≠⊤
  exact finite_tail g gi h tail

end Gap

end UV.OpticalMoment
