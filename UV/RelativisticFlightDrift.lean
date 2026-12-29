import UV.RelativisticFlightPower

/-! Uniform drift and second-order costs when a temporal primitive is divided by (1+|p|). -/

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

def kick (p:S) (c:ℂ) (s t:ℝ) (w:Track):=(c*(Z p t w-Z p s w)).re
def guard (n:ℕ) (x:ℝ):=1+x^(2*n)

theorem guard_nn (n:ℕ) (x:ℝ):0≤guard n x:=by unfold guard;rw [pow_mul];positivity

variable {p:S} {c:ℂ} {u:Track→ℝ}
theorem Scalar.guard_mom (a:Scalar hm T s u) (n:ℕ):Scalar hm T s (fun w=>guard n (u w)):=
  (Scalar.const _).add (a.pow _)
theorem kick_past (p:S) (c:ℂ) (h:s≤t):Scalar hm T t (kick p c s t):=
  ((Past.const c).mul ((Past.phase p le_rfl).sub (Past.phase p h))).real

theorem kick_norm (p:S) (c:ℂ) (s t:ℝ) (w:Track):|kick p c s t w|≤‖c‖*‖Z p t w-Z p s w‖:=
  (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)

theorem kick_scale (a:‖c‖*(1+‖p‖)≤1):‖c‖≤1 ∧ ‖p‖*‖c‖≤1:=by
  rw [mul_add,mul_one,mul_comm ‖c‖] at a
  constructor <;> nlinarith [norm_nonneg c,norm_nonneg p]

theorem kick_small (a:‖c‖*(1+‖p‖)≤1) (s t:ℝ) (w:Track):|kick p c s t w|≤2:=by
  refine (kick_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (kick_scale a).1).trans ?_)
  exact (norm_sub_le ..).trans_eq (by rw [Z_norm,Z_norm];norm_num)

theorem first_cost (a:Scalar hm T s u) (b:‖c‖*(1+‖p‖)≤1) (hs:0≤s) (l:s≤t) (ht:t≤T) (n:ℕ):
    (∫ w,u w^(2*n-1)*kick p c s t w ∂law m T)≤
    (t-s)*(∫ w,guard n (u w) ∂law m T):=by
  have d:=decay_cost hm p l
  have k:=((a.pow (2*n-1)).mul ((Past.const c).mul (Past.phase p le_rfl)).real)
  have i: ‖∫ w,u w^(2*n-1)*(c*Z p s w).re ∂law m T‖≤
      ‖c‖*(∫ w,guard n (u w) ∂law m T):=by
    rw [←integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono k.int.norm
      ((a.guard_mom n).int.const_mul _) fun w=>?_)
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    have h:|(c*Z p s w).re|≤‖c‖:=(Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul,Z_norm,mul_one])
    exact mul_le_mul h (lower_abs (Nat.sub_le (2*n) 1) _) (abs_nonneg _) (norm_nonneg _)
  have j:0≤(∫ w,guard n (u w) ∂law m T):=integral_nonneg fun _=>guard_nn ..
  unfold kick
  rw [(a.pow _).first p c hs l ht]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp d.1)),neg_sub,←Real.norm_eq_abs]
  refine (mul_le_mul d.2 i (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr l) (norm_nonneg _))).trans ?_
  rw [mul_assoc,←mul_assoc ‖p‖]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left j (kick_scale b).2) (sub_nonneg.mpr l)


end UV.Flight
