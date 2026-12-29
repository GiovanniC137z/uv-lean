import UV.OpticalEndpointLightCosine

/-! The covariance is the actual matrix element of the Euclidean transfer. Its cosine integral is taken over the whole positive time axis and summed only over active transitions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Transfer
variable {I Z:Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (b:HilbertBasis I ℂ Z) (v:Z)

theorem matrix (d:I→ℝ) (t:ℝ):
    ⟪v,flow b v d t⟫.re=∑' i,coeff b v i*damping t (d i):=by
  have p:=Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v (flow b v d t))
  refine (HasSum.tsum_eq (p.congr_fun (fun i=>?_))).symm
  rw [Complex.reCLM_apply,flow_at,←inner_conj_symm (b i) v,mul_left_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,Complex.ofReal_re,
    coeff,mul_comm]

theorem weighted_cos {k:ℝ} (p:0<k) (d:I→ℝ) (h:∀ i,coeff b v i≠0→k≤d i) (ν:ℝ):
    (∫ t in Ioi (0:ℝ),cos (ν*t)*⟪v,flow b v d t⟫.re)=
      ∑' i,coeff b v i*(d i/(ν^2+d i^2)):=by
  let S:=Function.support (coeff b v)
  letI :Countable (↥S):=(parseval b v).summable.countable_support.to_subtype
  let F (i:S) (t:ℝ):=coeff b v i*(cos (ν*t)*exp (-t*d i))
  have w (i:S):k≤d i:=h i i.property
  have a (i:S):IntegrableOn (F i) (Ioi (0:ℝ)):=(cos_decay p (w i) ν).1.const_mul _
  have s:Summable fun i:S=>∫ t in Ioi (0:ℝ),‖F i t‖:=by
    refine (((parseval b v).summable.subtype S).mul_right k⁻¹).of_nonneg_of_le
      (fun _=>integral_nonneg (fun _=>norm_nonneg _)) fun i=>?_
    have q:0≤coeff b v i:=sq_nonneg _
    simp only [F,norm_mul,Real.norm_of_nonneg q]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [norm_mul] using
      (cos_decay p (w i) ν).2) q
  have l:=(hasSum_integral_of_summable_integral_norm a s).tsum_eq.symm
  have c:∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      cos (ν*t)*⟪v,flow b v d t⟫.re=∑' i:S,F i t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [matrix,←tsum_subtype_eq_of_support_subset (s:=S) (f:=fun i=>coeff b v i*damping t (d i)) (by
      intro i u q
      exact u (by simp only [q,zero_mul])),←tsum_mul_left]
    refine tsum_congr fun i=>?_
    rw [damping,abs_of_pos ht,max_eq_right (p.le.trans (w i))]
    unfold F;ring
  rw [integral_congr_ae c,l]
  rw [←tsum_subtype_eq_of_support_subset (s:=S) (f:=fun i=>coeff b v i*(d i/(ν^2+d i^2))) (by
    intro i u q;exact u (by simp only [q,zero_mul]))]
  refine tsum_congr fun i=>?_
  unfold F
  rw [integral_const_mul,cosine (p.trans_le (w i))]

end Transfer

end UV.RadialLight
