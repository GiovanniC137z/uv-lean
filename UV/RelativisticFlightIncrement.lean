import UV.RelativisticFlightScalar

/-! The exact conditional variance cost for the unit spatial phase, including its drift. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}
variable {s t:ℝ} {hm:0<m} {x y:Track→ℂ}

theorem norm_increment (p:S) (s t:ℝ) (w:Track):
    ‖Z p t w-Z p s w‖^2=2-2*(conj (Z p s w)*Z p t w).re:=by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Z_norm,Z_norm,mul_comm (conj _)]
  norm_num

theorem phase_pair (p:S) (s:ℝ) (w:Track):conj (Z p s w)*Z p s w=1:=by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Z_norm]
  norm_num

theorem Past.square (p:S) (h:s≤t):Scalar hm T t (fun w=>‖Z p t w-Z p s w‖^2):=by
  simp_rw [norm_increment]
  exact (Scalar.const 2).sub ((Scalar.const 2).mul
    (((Past.phase p h).star.mul (Past.phase p le_rfl)).real))

theorem Scalar.second {u:Track→ℝ} (h:Scalar hm T s u) (p:S) (hs:0≤s) (l:s≤t) (ht:t≤T):
    (∫ w,u w*‖Z p t w-Z p s w‖^2 ∂law m T)=
    (2*(1-decay m p s t))*(∫ w,u w ∂law m T):=by
  have a:=h.past.mul (Past.phase p le_rfl).star
  have b:=(a.mono l).mul (Past.phase p le_rfl)
  have e (w):u w*‖Z p t w-Z p s w‖^2=
      2*u w-2*((u w:ℂ)*conj (Z p s w)*Z p t w).re:=by
    rw [norm_increment,mul_assoc (u w:ℂ),Complex.re_ofReal_mul];ring
  simp_rw [e]
  rw [integral_sub (h.int.const_mul _) (b.real.int.const_mul _),integral_const_mul,
    integral_const_mul,re_int b.int,a.expected p hs l ht,Complex.re_ofReal_mul]
  simp_rw [mul_assoc (u _:ℂ),phase_pair,mul_one,integral_complex_ofReal,Complex.ofReal_re]
  ring

theorem phase_diff (hm:0<m) (p:S) (hs:0≤s) (l:s≤t) (ht:t≤T):
    (∫ w,‖Z p t w-Z p s w‖^2 ∂law m T)≤2*(t-s)*‖p‖:=by
  simpa only [one_mul,integral_const,smul_eq_mul,mul_one,show (law m T).real univ=1 by simp,
    mul_assoc] using (((Scalar.const (hm:=hm) (T:=T) (s:=s) 1).second p hs l ht).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decay_cost hm p l).2
        (by norm_num: (0:ℝ)≤2)) (integral_nonneg fun _=>zero_le_one)))


end UV.Flight
