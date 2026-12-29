import UV.PauliFierzHeat

/-! Uniform control of scalar heat differences at every energy, including when one time is exactly zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

namespace Spectral

theorem exp_increment {E s t:ℝ} (h:0≤E) (hs:0≤s) (k:s≤t) :
    ‖exp (-t*E)-exp (-s*E)‖≤E*(t-s):=by
  have d:=sub_nonneg.mpr k
  have z:exp (-t*E)≤exp (-s*E):=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg k) h)
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr z),
    show -t*E= -s*E+ -(E*(t-s)) by ring,exp_add]
  calc
    _=exp (-s*E)*(1-exp (-(E*(t-s)))):=by ring
    _≤exp (-s*E)*(E*(t-s)):=mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(E*(t-s)))])
      (exp_pos _).le
    _≤_:=mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by nlinarith))

theorem exp_step {E s t:ℝ} (h:0≤E) (hs:0≤s) (ht:0≤t) :
    ‖exp (-t*E)-exp (-s*E)‖≤E*‖t-s‖:=by
  rcases le_total s t with k|k
  · rw [Real.norm_of_nonneg (sub_nonneg.mpr k)]
    exact exp_increment h hs k
  rw [norm_sub_rev,norm_sub_rev t,Real.norm_of_nonneg (sub_nonneg.mpr k)]
  exact exp_increment h ht k

theorem exp_deriv (E t:ℝ):
    HasDerivAt (fun s=>exp (-s*E)) (-(E*exp (-t*E))) t:=by
  convert ((hasDerivAt_id' t).neg.mul_const E).exp using 1;simp only [Pi.neg_apply];ring

def col (s q:ℝ):=ht s q*q

theorem col_diff {s t q:ℝ} (hs:0≤s) (ht':0≤t) (hq:0<q):
    ‖col s q-col t q‖≤‖s-t‖:=by
  rw [col,col,ht_pos hs hq,ht_pos ht' hq,←sub_mul,norm_mul,Real.norm_of_nonneg hq.le]
  exact (mul_le_mul_of_nonneg_right (exp_step (inv_nonneg.mpr hq.le) ht' hs) hq.le).trans_eq
    (by field_simp)

theorem col_deriv {q t:ℝ} (hq:0<q) (b:0<t):
    HasDerivAt (fun s=>col s q) (-ht t q) t:=by
  have k:-(q⁻¹*exp (-t*q⁻¹))*q= -ht t q:=by rw [ht_pos b.le hq];field_simp
  rw [←k]
  apply ((exp_deriv q⁻¹ t).mul_const q).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds b] with s hs
  rw [col,ht_pos hs.le hq]

end Spectral

end UV.PauliFierz
