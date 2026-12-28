import UV.OpticalEndpointModel

/-! A single transverse end with the heat-width factor from the Wilson derivative. Two squared ends can be integrated at unrelated times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable {cal : Bool} (M : Model cal)

def lineT (z : Photon) :=
  if z.1=0 then 0 else (z.2^2+‖M.momentum z.1‖^2)⁻¹

def trans (r : ℝ) (z : Photon) :=
  M.pulse r*exp (-(M.width r*‖M.momentum z.1‖))*sqrt (M.lineT z)

theorem lineT_nn (z : Photon) : 0≤M.lineT z := by
  unfold lineT
  split <;> positivity

theorem trans_nn (r : ℝ) (z : Photon) : 0≤M.trans r z :=
  mul_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _) (exp_nonneg _)) (sqrt_nonneg _)

theorem transverse_entry (r : ℝ) (z : Photon) :
    M.trans r z ^2 = M.pulse r ^2 * orderedTorusTransverse M.δ (M.width r) z.1 z.2 := by
  rw [trans,mul_pow,mul_pow,sq_sqrt (M.lineT_nn _),sq (exp _),←exp_add,
    show -(M.width r*‖M.momentum z.1‖)+ -(M.width r*‖M.momentum z.1‖)=
      -(2*M.width r*‖M.momentum z.1‖) by ring]
  by_cases h : z.1=0
  · simp [lineT,orderedTorusTransverse,h]
  · simp [lineT,orderedTorusTransverse,h,momentum,div_eq_mul_inv,mul_assoc]

def AT := π*(26/M.d)*exp (2*M.a*M.d)/(2*M.a*M.d)^2

theorem AT_pos : 0<M.AT := by
  have d:=M.hd
  have a:=M.ha
  unfold AT
  positivity

def transPrice (r : ℝ) := if cal then M.AT else M.AT*r⁻¹^2

theorem transPrice_bound {p:M.Path} {t:ℝ} (ht:t∈Icc 0 M.T) :
    M.transPrice (p.val t)≤M.AT*M.size p := by
  cases cal with
  | true => exact le_mul_of_one_le_right M.AT_pos.le (M.size_one p)
  | false =>
    apply mul_le_mul_of_nonneg_left _ M.AT_pos.le
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (p.property t ht).le)
      (Gap.peak_controls M.ht p ht) 2).trans
        (le_add_of_nonneg_left (add_nonneg zero_le_one (M.B_nonneg p)))

theorem calibrated (r : ℝ) (h : r∈Ioc (0:ℝ) 1) :
    M.pulse r^2*(π*((26/M.d)*(exp (2*M.width r*M.d)/(2*M.width r*M.d)^2))) ≤ M.transPrice r := by
  have pw:=M.width_pos h.1
  have pa:=M.ha
  have pd:=M.hd
  obtain ⟨k,u,b⟩:=M.comparison h
  have e:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (by norm_num : (0:ℝ)≤2)) pd.le)
  cases cal with
  | true =>
    have q:=pow_le_pow_left₀ (mul_nonneg pa.le (M.pulse_pos h.1).le)
      (show M.a*M.pulse r≤M.width r from k) 2
    have H:=mul_le_mul q e (exp_nonneg _) (sq_nonneg _)
    simp only [transPrice,if_true,AT]
    field_simp
    convert H using 1 <;> ring
  | false =>
    have w : M.width r=M.a*r:=k
    have v:=h.1
    have H := mul_le_mul (pow_le_one₀ (M.pulse_pos h.1).le b (n:=2)) e
      (exp_nonneg _) zero_le_one
    rw [w] at H
    simp only [transPrice,Bool.false_eq_true,if_false,AT,w]
    field_simp
    convert H using 1 <;> ring

theorem transverse (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) :
    (∫⁻ z,ENNReal.ofReal (M.trans r z ^2) ∂photonLaw)≤ENNReal.ofReal (M.transPrice r) := by
  have pw:=M.width_pos hr.1
  have d:=M.hd
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  simp only [transverse_entry, ENNReal.ofReal_mul (sq_nonneg _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (ordered_torus_photon_time M.hd M.gap (M.width r) _).1,ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (ordered_torus_spatial_chord_budgets M.hd M.gap pw).1)).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul pi_pos.le,
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (M.calibrated r hr)

end Model

end UV.OpticalMoment
