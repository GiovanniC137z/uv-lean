import UV.OpticalEndpointLightIMS

/-! The weak eigenvector equation controls simultaneous growth of the remaining energy and selected occupation. The estimate is independent of the weight truncation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem cut_mass (N:ℕ) (x:M.D):‖M.base (M.cut N x)‖^2≤‖M.raise x‖^2:=by
  have p:HasSum (fun n:ℕ=>((n:ℝ)+1)*‖M.base x n‖^2) (‖M.raise x‖^2):=by
    rw [M.up_mass]
    simpa only [add_mul,one_mul] using (M.number x).add (squares (M.base x))
  refine hasSum_le ?_ (squares _) p
  intro i
  rw [M.cut_base,norm_smul,Complex.norm_real,Real.norm_of_nonneg (weight_bds N i).1,mul_pow,
    weight,amp_sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left (i+1) N) (sq_nonneg _)

theorem same_weight (N:ℕ) (x:M.D):
    (M.q (M.cut N (M.cut N x)) x).re=
      ‖(M.cut N x).val‖^2+M.k*‖M.lower (M.cut N x)‖^2+
      ⟪M.mark (M.cut N (M.cut N x)),M.mark x⟫.re:=by
  rw [M.q_eq,multiplier _ _ _ _ (M.cut_val N x) (M.cut_val N _),
    multiplier _ _ _ _ (M.cut_lower N x) (M.cut_lower N _),Complex.add_re,
    Complex.add_re,Complex.re_ofReal_mul,self_re,self_re]

variable {x:M.D} {E:ℝ}
def price (x:M.D) (E:ℝ):=|E| *‖M.raise x‖^2+2*(‖M.up x‖^2+‖M.dn x‖^2)

theorem cut_bound (w:M.Wave E x) (N:ℕ):
    ‖(M.cut N x).val‖^2+M.k*‖M.lower (M.cut N x)‖^2≤M.price x E:=by
  have t:=congrArg Complex.re (w (M.cut N (M.cut N x)))
  rw [M.same_weight,multiplier _ _ _ _ (M.cut_base N x) (M.cut_base N _),Complex.re_ofReal_mul,
    self_re] at t
  have b:=mul_le_mul (le_abs_self E) (M.cut_mass N x) (sq_nonneg _) (abs_nonneg _)
  unfold price
  linarith only [t,b,sq_nonneg ‖M.mark (M.cut N x)‖,M.mark_cost N x]

end Mode

end UV.RadialLight
