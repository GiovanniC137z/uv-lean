import UV.OpticalEndpointFormGap
import UV.OpticalEndpointFormFatou
import UV.Convergence

/-! Any real inverse power is paid by a positive exponential. All bounds concern the actual L² state including its Fock components. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {c ε:ℝ}

open Chart
variable {θ:ℝ}

theorem protects (t:0<c) (a:0<θ) (q:ℝ):
    ∃ K:ℝ,0≤K ∧ ∀ r∈interval,r^(-q)≤K*signal c 0 θ r:=by
  obtain ⟨k,l⟩:=exists_nat_gt q
  let D:ℝ:=k.factorial/(2*c)^k
  have z:0≤D:=by unfold D;positivity
  refine ⟨D/θ,by positivity,fun r hr=>?_⟩
  have b:=hr.1
  have g: r^(-q)≤((r^3)⁻¹)^k:=by
    rw [←Real.rpow_neg_one,←Real.rpow_natCast_mul b.le,←Real.rpow_mul_natCast b.le]
    apply Real.rpow_le_rpow_of_exponent_ge b hr.2.le
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have j:=UV.pow_mul_exp_neg_le (show 0<2*c by positivity) (show 0≤(r^3)⁻¹ by positivity) k
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at j
  apply g.trans (j.trans ?_)
  have y:exp (2*c*(r^3)⁻¹)=ag c 0 r^2:=by
    rw [ag,add_zero,sq,←exp_add]
    congr 1;ring
  rw [y,signal,←mul_assoc,div_mul_div_cancel₀ a.ne']
  exact mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (pow_pos b 8)).mpr (mul_le_of_le_one_right z (pow_le_one₀ b.le hr.2.le))) (sq_nonneg _)

variable {S:Type} [NormedAddCommGroup S] {u:Space S}
def exponentialMass (c:ℝ) (u:Space S):Prop:=
  Integrable (fun r:ℝ=>(r^8)⁻¹*exp (2*c/r^3)*‖u r‖^2) dr
def moments (u:Space S):Prop:=∀ q:ℝ,Integrable (fun r=>r^(-q)*‖u r‖^2) dr

theorem mass_of_bill (a:0<θ) (b:bill (signal c 0 θ) u<⊤):
    exponentialMass c u:=by
  have m:Integrable (fun r=>signal c 0 θ r*‖u r‖^2) dr:=
    ⟨((signal_m ..).mul ((Lp.stronglyMeasurable u).norm.measurable.pow_const _)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _=>by
      dsimp only [Pi.zero_apply,signal];positivity)).mpr b⟩
  apply (m.const_mul θ⁻¹).congr
  filter_upwards with r
  dsimp only [signal,ag]
  rw [add_zero,sq,←exp_add,show c/r^3+c/r^3=2*c/r^3 by ring]
  field_simp

theorem moments_of_bill (t:0<c) (a:0<θ) (b:bill (signal c 0 θ) u<⊤):
    moments u:=by
  have m:Integrable (fun r=>signal c 0 θ r*‖u r‖^2) dr:=
    ⟨((signal_m ..).mul ((Lp.stronglyMeasurable u).norm.measurable.pow_const _)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _=>by
      dsimp only [Pi.zero_apply,signal];positivity)).mpr b⟩
  intro q
  obtain ⟨K,_,k⟩:=protects t a q
  apply (m.const_mul K).mono' ((measurable_id.pow_const _).mul
    ((Lp.stronglyMeasurable u).norm.measurable.pow_const _)).aestronglyMeasurable
  filter_upwards [radial_ae] with r h
  rw [id_eq,Real.norm_of_nonneg (mul_nonneg (rpow_nonneg h.1.le _) (sq_nonneg _)),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (k r h) (sq_nonneg _)

end Decay

end UV.WilsonForm
