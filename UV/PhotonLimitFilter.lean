import UV.PhotonLimitMixing
import UV.PhotonLimitAbelPositive

/-! The one-sided Maxwell oscillator and linearity of the damped transform on bounded continuous time functions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


def base (k t:ℝ):=exp (-k*|t|)/(2*k)

theorem b_cont (k:ℝ):Continuous (base k):=by unfold base;fun_prop
theorem b_even (k t:ℝ):base k (-t)=base k t:=by rw [base,abs_neg];rfl
theorem b_bound {k:ℝ} (p:0<k) (t:ℝ):|base k t|≤1/(2*k):=by
  rw [base,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))) (by positivity)

def wave (F:ℝ→ℝ) (a ω t:ℝ):=exp (-a*t)*modulate F ω t

theorem wave_int {F:ℝ→ℝ} (c:Continuous F) (b:∃ M,∀ t,|F t|≤M) {a:ℝ} (p:0<a)
    (ω:ℝ):IntegrableOn (wave F a ω) (Ioi 0):=by
  obtain ⟨M,h⟩:=b
  have q:= (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr p) 0).mul_const M
  have w:Continuous (wave F a ω):=by unfold wave modulate;fun_prop
  refine q.mono' w.aestronglyMeasurable (ae_of_all _ fun x=>?_)
  rw [wave,modulate,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
    (abs_cos_le_one _)).trans (h _)) (exp_nonneg _)

theorem bare {k a:ℝ} (u:0<k) (p:0<a) (ω:ℝ):
    abel a (modulate (base k) ω)=value ω (k+a)/(2*k):=by
  have e:=UV.RadialLight.Transfer.cosine (add_pos u p) ω
  rw [value,←e,←integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [modulate,base,abs_of_pos ht,show -t*(k+a)= -a*t+-k*t by ring,exp_add]
  ring

theorem linear {F G:ℝ→ℝ} (f:Continuous F) (g:Continuous G)
    (b:∃ M,∀ t,|F t|≤M) (d:∃ M,∀ t,|G t|≤M)
    {a:ℝ} (p:0<a) (ω c e:ℝ):
    abel a (modulate (fun t=>c*F t-e*G t) ω)=
      c*abel a (modulate F ω)-e*abel a (modulate G ω):=by
  change _=c*(∫ t in Ioi (0:ℝ),wave F a ω t)-e*(∫ t in Ioi (0:ℝ),wave G a ω t)
  rw [←integral_const_mul,←integral_const_mul,←integral_sub
    ((wave_int f b p ω).const_mul _) ((wave_int g d p ω).const_mul _)]
  apply integral_congr_ae
  filter_upwards with t
  unfold modulate wave modulate
  ring

end Spectral
end UV.PhotonLimit
