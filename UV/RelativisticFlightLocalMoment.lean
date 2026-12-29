import UV.RelativisticFlightAllLp

/-! The jump intensity inequality for every integer l≥2, before and after removal of half the optical exponential. All spatial powers and the independent normal weight remain visible. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def radialMoment (m:ℝ) (p:S) (n:ℕ):=∫⁻ z,
    ENNReal.ofReal (‖z‖^n*exp (-((n:ℝ)*‖p‖*‖z‖))) ∂levy m

theorem radial_moment {m d:ℝ} {p:S} (hm:0<m) (a:0<d) (u:d≤‖p‖) {n:ℕ} (hn:2≤n):
    ENNReal.ofReal (L p^n)*radialMoment m p n≤ENNReal.ofReal (lengthRate d n*L p):=by
  refine le_trans ?_ (length_power hm a u hn)
  rw [radialMoment,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_of_eq
  apply lintegral_congr
  intro z
  dsimp only
  rw [←ENNReal.ofReal_mul (pow_nonneg (L_pos _).le _),mul_pow,jumpSize,mul_pow,
    ←Real.exp_nat_mul,mul_neg,mul_assoc (n:ℝ)]

theorem jump_moment {m d a:ℝ} {p:S} (hm:0<m) (g:0<d) (u:d≤‖p‖) (ha:0<a) {n:ℕ} (hn:2≤n):
    let I:=ENNReal.ofReal (L p^n*exp (-((n:ℝ)*a*‖p‖/2)))*radialMoment m p n
    I≤ENNReal.ofReal (lengthRate d n*L p*exp (-((n:ℝ)*a*‖p‖/2))) ∧
    I≤ENNReal.ofReal (lengthRate d n*(1+a⁻¹)):=by
  dsimp only
  have c:=lengthRate_nn g n
  have b:=L_pos p
  have h:=mul_le_mul' (radial_moment hm g u hn)
    (le_refl (ENNReal.ofReal (exp (-((n:ℝ)*a*‖p‖/2)))))
  rw [mul_right_comm (ENNReal.ofReal (L p^n)),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)] at h
  refine ⟨h,h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (length_damping ha p hn) c


end UV.Flight
