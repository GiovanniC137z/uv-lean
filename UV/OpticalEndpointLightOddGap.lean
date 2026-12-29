import UV.OpticalEndpointLightParity
import UV.OpticalEndpointLightLowering

/-! Every eigenvector below one free photon quantum above the ground has vanishing odd projection. Thus the coordinate creates only transitions of energy at least k. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem masked (x y:Ladder V) (p:ℕ→Prop) [DecidablePred p]
    (e:∀ n,x n=if p n then y n else 0):⟪x,y⟫=⟪x,x⟫:=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun n=>by rw [e];split <;> simp

theorem odd_pair (x:M.D):M.q (M.odd x) x=M.q (M.odd x) (M.odd x):=by
  rw [M.q_eq,M.q_eq,masked _ _ _ (M.odd_val x),masked _ _ _ (M.odd_lower x),
    masked _ _ _ (M.odd_mark x)]

theorem row_norm (x:M.D):(M.q x x).re=‖M.into x‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) (M.into x)).symm

theorem odd_eq (x:M.D) {E:ℝ} (h:M.Wave E x):‖M.into (M.odd x)‖^2=E*‖M.base (M.odd x)‖^2:=by
  have e:=h (M.odd x)
  rw [M.odd_pair,masked _ _ _ (M.odd_base x)] at e
  rw [←M.row_norm,e,Complex.re_ofReal_mul]
  exact congrArg (E*·) (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

def Even (x:M.D):Prop:=∀ n:ℕ,n%2=1→x.val n=0
variable {μ E:ℝ} {x:M.D}
theorem even_low (a:M.Bottom μ) (m:M.Wave E x) (t:E<μ+M.k):M.Even x:=by
  let y:=M.odd x
  have z:y.val 0=0:=by simp only [y,odd_val,Nat.zero_mod,zero_ne_one,if_false]
  have b:=a.2 (M.descend y)
  rw [M.norm_shift y z] at b
  have e:‖M.into y‖^2=E*‖M.base y‖^2:=M.odd_eq x m
  have w:M.base y=0:=by
    by_contra p
    linarith only [b,e,M.shift_comparison y z,
      mul_lt_mul_of_pos_right t (sq_pos_of_pos (norm_pos_iff.mpr p))]
  have d:y=0:=M.base_one (w.trans (map_zero M.base).symm)
  intro n hn
  have r:=congrArg (fun u:M.D=>u.val n) d
  change (M.odd x).val n=0 at r
  rwa [M.odd_val,if_pos hn] at r

end Mode

end UV.RadialLight
