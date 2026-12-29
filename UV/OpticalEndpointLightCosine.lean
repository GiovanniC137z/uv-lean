import UV.OpticalEndpointLightLimit

/-! The positive-time Fourier cosine integral of one excitation. Keeping the decay positive makes the transform an ordinary absolutely convergent integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Transfer
variable {I Z:Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (b:HilbertBasis I ℂ Z) (v:Z)

theorem cosine {a:ℝ} (p:0<a) (ν:ℝ):
    (∫ t in Ioi (0:ℝ),cos (ν*t)*exp (-t*a))=a/(ν^2+a^2):=by
  let z:ℂ:= -(a:ℂ)+ν*Complex.I
  have n:z.re<0:=by simpa [z] using p
  have h (t:ℝ):cos (ν*t)*exp (-t*a)=(Complex.exp (z*t)).re:=by
    have e:z*(t:ℂ)=((ν*t:ℝ):ℂ)*Complex.I+((-t*a:ℝ):ℂ):=by
      simp only [z,Complex.ofReal_mul,Complex.ofReal_neg];ring
    rw [e,Complex.exp_add,←Complex.ofReal_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
  simp_rw [h]
  change (∫ t in Ioi (0:ℝ), Complex.reCLM (Complex.exp (z*t)))=_
  rw [Complex.reCLM.integral_comp_comm (integrableOn_exp_mul_complex_Ioi n _),
    integral_exp_mul_complex_Ioi n,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    neg_div,one_div,Complex.reCLM_apply,Complex.neg_re,Complex.inv_re,Complex.normSq_apply]
  simp [z,sq,add_comm,neg_div]

theorem cos_decay {k a:ℝ} (p:0<k) (b:k≤a) (ν:ℝ):
    IntegrableOn (fun t=>cos (ν*t)*exp (-t*a)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ),‖cos (ν*t)*exp (-t*a)‖)≤k⁻¹:=by
  have h:=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr p) 0
  have v:∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),‖cos (ν*t)*exp (-t*a)‖≤exp (-k*t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t m
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_of_le_one_left (exp_nonneg _) (abs_cos_le_one _)).trans (exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left b (le_of_lt (show 0<t from m))]
  have i:IntegrableOn (fun t=>cos (ν*t)*exp (-t*a)) (Ioi (0:ℝ)):=
    h.mono' (by fun_prop) v
  refine ⟨i,(integral_mono_ae i.norm h v).trans_eq ?_⟩
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr p)]
  simp

end Transfer

end UV.RadialLight
