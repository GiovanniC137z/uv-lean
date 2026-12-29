import UV.RelativisticFlightChord

/-! The |z| rise on a jump is essential. The exact heat loss bounds the squared mark at every inverse lapse and integrates to just one power of spatial frequency. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def H (d:ℝ):=1+d⁻¹
theorem H_one {d:ℝ} (a:0<d):1≤H d:=le_add_of_nonneg_right (by positivity)

def L (p:S):=1+‖p‖
theorem L_pos (p:S):0<L p:=by unfold L;positivity

def lifted (d:ℝ) (p:S) (a:Leap):=loss (L p) a.1*((H d)^2+‖a.2‖^2)
theorem lifted_pos (d:ℝ) (p:S) (a:Leap):0≤lifted d p a:=
  mul_nonneg (loss_nn ..) (by positivity)
theorem lifted_m (d:ℝ) (p:S):Measurable (lifted d p):=
  ((loss_m _).comp measurable_fst).mul (measurable_const.add (measurable_snd.norm.pow_const _))

theorem damp_one (x:ℝ):x*exp (-x)≤1:=by
  rw [Real.exp_neg,←div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr (by linarith [Real.add_one_le_exp x])
theorem survival_loss (r v:ℝ):survival r v*(r/v)^2≤loss r v:=by
  have c:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((r/v)^2))
    (survival_pos r v).le
  rw [mul_add,mul_one,show survival r v*exp ((r/v)^2)=1 by rw [survival,←exp_add,neg_add_cancel,exp_zero]] at c
  unfold loss;linarith

variable {d:ℝ} {p e:S}
theorem raised_le (h:‖e‖≤1) (p z:S):L p*‖ray p e z‖≤L p*‖z‖:=by
  refine mul_le_mul_of_nonneg_left ((ray_norm h ..).trans ?_) (L_pos _).le
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp) (norm_nonneg _)))

theorem raised_uniform (a:0<d) (u:d≤‖p‖) (h:‖e‖≤1) (z:S):L p*‖ray p e z‖≤H d:=by
  have c:‖p‖*‖ray p e z‖≤1:=by
    refine (mul_le_mul_of_nonneg_left (ray_norm h p z) (norm_nonneg _)).trans ?_
    rw [←mul_assoc,neg_mul]
    exact damp_one _
  have b:‖ray p e z‖≤d⁻¹:=by
    rw [←one_div,le_div_iff₀ a,mul_comm]
    exact (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans c
  rw [L,H,add_mul,one_mul,add_comm]
  exact add_le_add c b

theorem raised_square (a:0<d) (u:d≤‖p‖) (h:‖e‖≤1) (z:Leap):
    (L p*‖ray p e (shift z)‖)^2≤lifted d p z:=by
  let y:=L p*‖ray p e (shift z)‖
  have b:0≤y:=mul_nonneg (L_pos _).le (norm_nonneg _)
  have c:y^2≤(L p/z.1)^2*‖z.2‖^2:=by
    refine (pow_le_pow_left₀ b (raised_le h p _) 2).trans_eq ?_
    rw [mul_pow,shift_squared,div_pow];ring
  have k:=pow_le_pow_left₀ b (raised_uniform a u h (shift z)) 2
  calc
    _ = loss (L p) z.1*y^2+survival (L p) z.1*y^2:=by unfold loss y;ring
    _ ≤ loss (L p) z.1*H d^2+survival (L p) z.1*((L p/z.1)^2*‖z.2‖^2):=
      add_le_add (mul_le_mul_of_nonneg_left k (loss_nn ..))
        (mul_le_mul_of_nonneg_left c (survival_pos ..).le)
    _ ≤ _ :=by
      rw [lifted,mul_add (loss _ _),←mul_assoc (survival _ _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (survival_loss ..) (sq_nonneg _))


end UV.Flight
