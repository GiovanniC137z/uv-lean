import UV.OpticalEndpointLightFilter

/-! The normalized Euclidean evolution converges strongly to the full ground projection, whether or not the lowest level is simple. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Transfer
variable {I Z:Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (b:HilbertBasis I ℂ Z) (v:Z)

theorem atInfinity {r:ℝ} (h:0≤r):
    Tendsto (fun t:ℝ=>damping t r) atTop (𝓝 (project r)):=by
  rcases h.eq_or_lt with z|p
  · subst r;simp [damping,project]
  rw [project,if_neg p.ne']
  apply tendsto_exp_atBot.comp
  change Tendsto (fun t:ℝ=> -|t| *max 0 r) atTop atBot
  simp_rw [max_eq_right p.le]
  exact (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop).atBot_mul_const p

theorem heat_coeff (d:I→ℝ) (t:ℝ) (i:I):
    coeff b (flow b v d t-bottom b v d) i=
      (damping t (d i)-project (d i))^2*coeff b v i:=by
  rw [coeff,norm_inner_symm,inner_sub_right,flow_at,bottom_at,←sub_mul,←Complex.ofReal_sub,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_inner_symm];rfl
theorem limit (d:I→ℝ) (h:∀ i,0≤d i):
    Tendsto (flow b v d) atTop (𝓝 (bottom b v d)):=by
  have k:Tendsto (fun t:ℝ=>∑' i,coeff b (flow b v d t-bottom b v d) i)
      atTop (𝓝 (∑' _i:I,(0:ℝ))):=by
    apply tendsto_tsum_of_dominated_convergence (parseval b v).summable
    · intro i
      simp only [heat_coeff]
      simpa using (((atInfinity (h i)).sub_const (project (d i))).pow 2).mul_const (coeff b v i)
    refine .of_forall fun t i=>?_
    rw [heat_coeff,coeff,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    rw [←sq_abs,show (1:ℝ)=1^2 from (one_pow 2).symm]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_le.mpr (by constructor <;> linarith only [(cost t (d i)).1,(cost t (d i)).2,
      (scale (d i)).1,(scale (d i)).2])
  rw [tsum_zero] at k
  have a:=k.sqrt
  simp_rw [(parseval b _).tsum_eq,Real.sqrt_sq (norm_nonneg _),sqrt_zero] at a
  exact tendsto_iff_norm_sub_tendsto_zero.mpr a

end Transfer

end UV.RadialLight
