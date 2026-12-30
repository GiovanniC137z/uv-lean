import UV.MeasuredFinishPair

/-! Exact normalization of the native two-particle cut weight, including the integrable singular endpoint. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


def w (t v : ℝ) := (1+v)/√(1-(1+v)/t)
def den (t : ℝ) := ∫ v in Ioc 0 (t-1),w t v
def R (t : ℝ) := (∫ v in Ioc 0 (t-1),w t v*ballMark (√v)^2)/den t

theorem w_nonneg (t v : ℝ) (hv : 0≤v) : 0≤w t v := by unfold w;positivity

theorem denominator (ht : 1<t) :
    IntegrableOn (w t) (Ioc 0 (t-1)) ∧ den t = 4*t^2*√(1-1/t)*(1+1/(2*t))/3 := by
  let b := fun v : ℝ => √(1-(1+v)/t)
  let P := fun v => (-2*t^2)*(b v-(b v)^3/3)
  have hp : 0<t := by linarith
  have hP : ContinuousOn P (Icc 0 (t-1)) := by unfold P b;fun_prop
  have hd (v : ℝ) (hv : v∈Ioo 0 (t-1)) : HasDerivAt P (w t v) v := by
    have hx : 0<1-(1+v)/t := sub_pos.mpr ((div_lt_one hp).mpr (by linarith [hv.2]))
    have hb : HasDerivAt b (-(1/t)/(2*b v)) v := by
      exact (((((hasDerivAt_id' v).const_add 1).div_const t).const_sub 1).sqrt hx.ne')
    convert (hb.sub ((hb.pow 3).div_const 3)).const_mul (-2*t^2) using 1
    have hbb : (b v)^2=1-(1+v)/t := Real.sq_sqrt hx.le
    have hv' : 0<b v := sqrt_pos.2 hx
    change (1+v)/b v=_
    norm_num only [Nat.cast_ofNat,Nat.reduceSub]
    rw [hbb]
    field_simp
    ring
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hP hd (fun v h => w_nonneg t v h.1.le)
  have hz := sub_nonneg.mpr ht.le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hP hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mpr hi)
  rw [intervalIntegral.integral_of_le hz] at he
  have hb0 : b (t-1)=0 := by simp [b,show 1+(t-1)=t by ring, hp.ne']
  have h0 : 0≤1-1/t := sub_nonneg.mpr (div_le_one_of_le₀ ht.le hp.le)
  refine ⟨hi,he.trans ?_⟩
  simp only [P,hb0,zero_pow (by decide : 3≠(0:ℕ)),zero_div,sub_zero,mul_zero,b,add_zero]
  rw [pow_succ _ 2,Real.sq_sqrt h0]
  field_simp
  ring

end UV.MarkThreshold
