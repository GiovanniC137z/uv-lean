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

variable (M : Model)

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

theorem calibrated (r : ℝ) (h : r∈Ioc (0:ℝ) 1) :
    M.pulse r^2*(π*((26/M.d)*(exp (2*M.width r*M.d)/(2*M.width r*M.d)^2))) ≤ M.AT := by
  have pw:=M.width_pos h.1
  have pa:=M.ha
  have pd:=M.hd
  obtain ⟨k,u,_⟩:=M.comparison h
  have q:=pow_le_pow_left₀ (mul_nonneg pa.le (M.pulse_pos h.1).le) k 2
  have e:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (by norm_num : (0:ℝ)≤2)) pd.le)
  have H:=mul_le_mul q e (exp_nonneg _) (sq_nonneg _)
  unfold AT
  field_simp
  convert H using 1 <;> ring

theorem transverse (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) :
    (∫⁻ z,ENNReal.ofReal (M.trans r z ^2) ∂photonLaw)≤ENNReal.ofReal M.AT := by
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
