import UV.RelativisticFlightJump

/-! The extra excursion bounds the full length power prior to transverse projection. All constants are uniform for positive masses and for nonzero torus modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def jumpSize (p z:S):=‖z‖*exp (-(‖p‖*‖z‖))
def lengthRate (d:ℝ) (n:ℕ):=H d^(n-2)*constant d
theorem lengthRate_nn {d:ℝ} (hd:0<d) (n:ℕ):0≤lengthRate d n:=
  mul_nonneg (pow_nonneg (zero_le_one.trans (H_one hd)) _) (constant_nn _)

variable {p:S} {d m:ℝ}
theorem size_nn (p z:S):0≤jumpSize p z:=by unfold jumpSize;positivity
theorem size_bounded (a:0<d) (u:d≤‖p‖) (z:S):L p*jumpSize p z≤H d:=by
  have c:‖p‖*jumpSize p z≤1:=by
    rw [jumpSize,←mul_assoc];exact damp_one _
  have b:jumpSize p z≤d⁻¹:=by
    rw [←one_div,le_div_iff₀ a,mul_comm]
    exact (mul_le_mul_of_nonneg_right u (size_nn ..)).trans c
  rw [L,H,add_mul,one_mul,add_comm];exact add_le_add c b
theorem size_square (a:0<d) (u:d≤‖p‖) (z:Leap):
    (L p*jumpSize p (shift z))^2≤lifted d p z:=by
  let y:=L p*jumpSize p (shift z)
  have b:0≤y:=mul_nonneg (L_pos _).le (size_nn ..)
  have c:y^2≤(L p/z.1)^2*‖z.2‖^2:=by
    have e:jumpSize p (shift z)≤‖shift z‖:=mul_le_of_le_one_right (norm_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    refine (pow_le_pow_left₀ b (mul_le_mul_of_nonneg_left e (L_pos p).le) 2).trans_eq ?_
    rw [mul_pow,shift_squared,div_pow];ring
  have k:=pow_le_pow_left₀ b (size_bounded a u (shift z)) 2
  calc
    _ = loss (L p) z.1*y^2+survival (L p) z.1*y^2:=by unfold loss y;ring
    _ ≤ loss (L p) z.1*H d^2+survival (L p) z.1*((L p/z.1)^2*‖z.2‖^2):=
      add_le_add (mul_le_mul_of_nonneg_left k (loss_nn ..))
        (mul_le_mul_of_nonneg_left c (survival_pos ..).le)
    _ ≤ _ :=by
      rw [lifted,mul_add (loss _ _),←mul_assoc (survival _ _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (survival_loss ..) (sq_nonneg _))

theorem length_power (hm:0<m) (a:0<d) (u:d≤‖p‖) {n:ℕ} (hn:2≤n):
    (∫⁻ z,ENNReal.ofReal ((L p*jumpSize p z)^n) ∂levy m)≤
      ENNReal.ofReal (lengthRate d n*L p):=by
  have v:0≤H d:=zero_le_one.trans (H_one a)
  rw [jump_integral m (by unfold jumpSize;fun_prop)]
  refine le_trans (b:=∫⁻ z,ENNReal.ofReal (H d^(n-2)*lifted d p z) ∂leaps m)
    (lintegral_mono fun z=>?_) ?_
  · apply ENNReal.ofReal_le_ofReal
    conv_lhs=>rw [←Nat.sub_add_cancel hn,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (L_pos _).le (size_nn ..)) (size_bounded a u _) _)
      (size_square a u _) (sq_nonneg _) (pow_nonneg v _)
  rw [←ofReal_integral_eq_lintegral_ofReal ((lifted_i d m p).const_mul _)
    (.of_forall fun z=>mul_nonneg (pow_nonneg v _) (lifted_pos ..)),integral_const_mul,
    lifted_mass hm,lengthRate,mul_comm (psi _ _),←mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (psi_bound hm (L_pos p).le)
    (lengthRate_nn a _))


end UV.Flight
