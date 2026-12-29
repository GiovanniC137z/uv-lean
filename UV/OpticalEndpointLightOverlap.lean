import UV.OpticalEndpointLightCreation
import UV.OpticalEndpointLightOddGap
import UV.OpticalEndpointLightSpectrum

/-! The bottom has nonzero overlap with the product of the free ground vectors. A form modulus on the unselected coordinates cannot raise the diagonal cost and only improves the nearest allowed photon exchange. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

structure Cone (M:Mode V Z) (u:Z) where
  A:V→V
  radial:∀ v,‖A v‖≤‖v‖
  physical:∀ v,‖M.J (A v)‖=‖M.J v‖
  same:∀ v,‖M.field (M.J (A v))‖=‖M.field (M.J v)‖
  better:∀ v w,⟪M.field (M.J v),M.field (M.J w)⟫.re≤
    ⟪M.field (M.J (A v)),M.field (M.J (A w))⟫.re
  visible:∀ v,v≠0→⟪M.J (A v),u⟫≠0

variable {u:Z} (B:M.Cone u)
def modulus (B:M.Cone u) (x:M.D):M.D:=by
  let y:Ladder V:=⟨fun n=>B.A (x.val n),seq_of_sum _ <|
    (squares x.val).summable.of_nonneg_of_le (fun _=>sq_nonneg _)
      fun _=>pow_le_pow_left₀ (norm_nonneg _) (B.radial _) _⟩
  refine ⟨y,(M.occupation x).congr fun n=>?_⟩
  change _=(n:ℝ)*‖M.J (B.A (x.val n))‖^2
  rw [B.physical];rfl
theorem mag_val (x:M.D) (i:ℕ):(M.modulus B x).val i=B.A (x.val i):=rfl
theorem mag_norm (x:M.D):‖M.base (M.modulus B x)‖=‖M.base x‖:=by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (squares _).unique ((squares _).congr_fun fun i=>by rw [base_at,mag_val,B.physical,base_at])

theorem mag_price (x:M.D):‖M.into (M.modulus B x)‖^2≤‖M.into x‖^2:=by
  refine hasSum_le ?_ (M.accounting _) (M.accounting _)
  intro i
  simp only [term,diag,cross,F,M.base_at,M.mag_val,B.physical,B.same]
  exact sub_le_sub (add_le_add (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (B.radial _) _) le_rfl) le_rfl)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (B.better _ _) (link_nn _)) (by norm_num))

variable {μ:ℝ} {x:M.D} (f:M.Bottom μ) (n:‖M.base x‖=1) (a:‖M.into x‖^2=μ)
include f n a in
theorem nonempty_zero:x.val 0≠0:=by
  intro h
  have t:=f.2 (M.descend x)
  rw [M.norm_shift x h,n,one_pow,mul_one] at t
  have v:=M.shift_comparison x h
  rw [n,one_pow,mul_one,a] at v
  linarith only [v,t,M.pos]
variable [CompleteSpace V] [CompleteSpace Z]
include B f n a in
theorem overlap:∃ y:M.D,M.Wave μ y ∧ ⟪M.base y,one 0 u⟫≠0:=by
  refine ⟨M.modulus B x,?_,?_⟩
  · apply M.full.at_bottom f.1 (fun v=>by rw [M.row_norm];exact f.2 _)
    have l:=f.2 (M.modulus B x)
    rw [M.mag_norm,n,one_pow,mul_one] at l
    rw [M.row_norm,M.mag_norm,n,one_pow,mul_one]
    exact le_antisymm ((M.mag_price B x).trans_eq a) l
  rw [one,lp.inner_single_right,M.base_at,M.mag_val]
  exact B.visible _ (M.nonempty_zero f n a)

end Mode

end UV.RadialLight
