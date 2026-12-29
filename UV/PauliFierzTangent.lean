import UV.PauliFierzEntry

/-! The derivative of the matrix element of the product of the two true semigroups. The kinetic cross terms are evaluated on the freely evolved test vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def bridge (t:ℝ) (f:Wave) (s:ℝ) :=
  (⟪B.colV x e (t-t*s),lift (B.free (t*s) f)⟫).re

variable {f:Wave}
theorem tangent_ip (h:Test f) (t w:ℝ):
    (⟪B.colV x e w,t • (-embed (B.H x 0 h.ket))⟫+
    ⟪(-t) • (-B.T x e w (B.vacuumImage x e)),embed h.ket⟫).re =
     -(t*(e*B.entry x e w (B.single x f)+e^2*B.entry x e w (B.contact x f))):=by
  rw [neg_smul_neg,←Complex.coe_smul,←Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,inner_neg_right,colV_swap,←mul_add,neg_add_eq_sub,←inner_sub_right,
    ←map_sub,splitting _ _ _ h,map_neg,map_add,inner_neg_right,inner_add_right]
  simp only [←Complex.coe_smul,map_smul,inner_smul_right,mul_neg,
    Complex.neg_re,Complex.re_ofReal_mul,Complex.add_re,entry,(B.single_test x h).lift_eq,
    (B.contact_test x h).lift_eq]

theorem bridge_derivative (h:Test f) {t s:ℝ} (ht:0<t) (hs:s∈Ioo (0:ℝ) 1):
    HasDerivAt (B.bridge x e t f)
      (-(t*(e*B.entry x e (t-t*s) (B.single x (B.free (t*s) f))+
         e^2*B.entry x e (t-t*s) (B.contact x (B.free (t*s) f))))) s:=by
  have u:HasDerivAt (fun r=>t*r) t s:=by simpa using (hasDerivAt_id' s).const_mul t
  have g:0<t-t*s:=by nlinarith [hs.2]
  have u':HasDerivAt (fun r=>t-t*r) (-t) s:=u.const_sub _
  have a:=((B.colV_der x e g).scomp s u').inner ℂ
    ((B.free_derivative x h (mul_pos ht hs.1)).scomp s u)
  have b:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s a
  rw [←B.tangent_ip x e (B.free_test (t*s) h) t (t-t*s)]
  unfold bridge
  simp only [(B.free_test _ h).lift_eq]
  exact b

theorem bridge_cont (h:Test f) {t:ℝ} (b:0≤t):ContinuousOn (B.bridge x e t f) (Icc 0 1):=by
  unfold bridge
  simp only [(B.free_test _ h).lift_eq]
  have a:ContinuousOn (fun s=>B.colV x e (t-t*s)) (Icc (0:ℝ) 1):=
    (B.colV_cont x e).comp (g:=B.colV x e) (f:=fun s=>t-t*s)
      (by fun_prop) (fun s hs=>show 0≤t-t*s from by nlinarith [hs.2])
  exact Complex.continuous_re.comp_continuousOn (a.inner
    ((embed_cont.comp ((B.free_cont h).comp (continuous_const.mul continuous_id))).continuousOn))

end Charge

end UV.PauliFierz
