import UV.MovingSeamMaxFullInterval
import UV.ChargedHeatPreparation

/-! Every positive inverse moment of this exact nonzero-charge marginal is finite. Retain the unitarized half-density in dr. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {b ν d : ℝ} {N : ℕ}

open private UV.ChargedBridge.radial_cost_identity from UV.ChargedHeatPreparation

theorem inverse_finite (hd : 0 < d) :
    Integrable (fun x : ℝ => |x|^(-d)) f.marginalLaw := by
  have h := (UV.ChargedBridge.radial_cost_identity (J:=j) a.eigen hd).1
  have hm : Measurable (fun x : ℝ => |x|^(-d)) := measurable_id.abs.pow_const _
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)).mpr ?_⟩
  have he : (∫⁻ x, ENNReal.ofReal (|x|^(-d)) ∂f.marginalLaw) =
      ∫⁻ x, ENNReal.ofReal (x^(-d)) ∂f.marginalLaw := by
    apply lintegral_congr_ae
    filter_upwards [charged_interior f] with x hx
    rw [abs_of_pos hx.1]
  rw [he,f.marginal_eq]
  exact h.trans_lt ENNReal.ofReal_lt_top

def markConst (N : ℕ) := ((N+1).factorial : ℝ) * exp 1

theorem markConst_pos (N : ℕ) : 0 < markConst N := by
  unfold markConst
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (exp_pos _)

def markBudget (s : ℝ) (N : ℕ) :=
  (markConst N)^s * ∫ r, |r|^(-(((N+1:ℕ):ℝ)*s)) ∂f.marginalLaw

theorem markBudget_nn (s : ℝ) (N : ℕ) : 0 ≤ markBudget f s N :=
  mul_nonneg (Real.rpow_nonneg (markConst_pos _).le _)
    (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))

theorem mark_point (hb : 0 ≤ b) (N : ℕ) (hr : r ∈ Ioo (0:ℝ) 1) :
    (1+b)*exp (-b*r) ≤ ((1+b)^N)⁻¹ * (markConst N * (r^(N+1))⁻¹) := by
  have hx := hr.1
  have h : ((1+b)*r)^(N+1) ≤ ((N+1).factorial:ℝ) * exp ((1+b)*r) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp
      (Real.pow_div_factorial_le_exp _ (by positivity) _)
      |>.trans_eq (mul_comm _ _)
  have e := mul_le_mul_of_nonneg_right h (exp_nonneg (-b*r))
  rw [mul_pow,mul_assoc ((↑(N+1).factorial):ℝ),←exp_add,show (1+b)*r + -b*r = r by ring] at e
  have d := e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.2.le) (Nat.cast_nonneg _))
  unfold markConst
  rw [le_inv_mul_iff₀ (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [pow_succ (1+b)] at d
  exact le_trans (le_of_eq (by ring)) d

end UV.MovingChargedDepth.Maximal
