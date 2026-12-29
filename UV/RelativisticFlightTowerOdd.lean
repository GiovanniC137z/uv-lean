import UV.RelativisticFlightTowerProfile
import UV.RelativisticFlightLocalMoment

/-! The displayed single-jump estimate, also for odd powers. The independent optical visit is integrated at the same jump as the full transverse chord. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

theorem jump_only {m d:ℝ} {p e:S} (hm:0<m) (hd:0<d) (b:d≤‖p‖)
    (h:‖e‖≤1) (g:2≤n):
    (∫⁻ z,ENNReal.ofReal ((L p*‖Flight.ray p e z‖)^n) ∂levy m)≤
      ENNReal.ofReal (lengthRate d n*L p):=by
  refine le_trans ?_ (radial_moment hm hd b g)
  rw [Flight.radialMoment,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  have u:=L_pos p
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (ray_norm h p z) u.le) n)).trans_eq ?_
  rw [mul_pow,mul_pow,←Real.exp_nat_mul,neg_mul,mul_neg,mul_assoc (n:ℝ),
    ENNReal.ofReal_mul (by positivity)]

theorem at_height {m d:ℝ} {p e:S} (hm:0<m) (hd:0<d) (b:d≤‖p‖)
    (h:‖e‖≤1) (g:2≤n) {a:ℝ} (ha:0<a) (ε:ℝ):
    (∫⁻ z,ENNReal.ofReal ((L p^(1+ε)*‖Flight.ray p e z‖*exp (-a*‖p‖))^n) ∂levy m)≤
      ENNReal.ofReal (lengthRate d n*L p^(1+n*ε)*exp (-a*‖p‖)):=by
  have u:=L_pos p
  have v:=lengthRate_nn hd n
  have w:(exp (-a*‖p‖))^n≤exp (-a*‖p‖):=
    pow_le_of_le_one (exp_nonneg _) (exp_unit p ha.le) (by omega)
  have t:=Real.rpow_pos_of_pos u ε
  refine le_trans (b:=∫⁻ z,ENNReal.ofReal ((L p^ε)^n*exp (-a*‖p‖))*
    ENNReal.ofReal ((L p*‖Flight.ray p e z‖)^n) ∂levy m) (lintegral_mono fun z=>?_) ?_
  · rw [←ENNReal.ofReal_mul (by positivity),Real.rpow_add u,Real.rpow_one,mul_pow _ (exp _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left w (by positivity)).trans_eq ?_)
    simp only [mul_pow]
    ring
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (jump_only hm hd b h g)).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity),Real.rpow_add u,Real.rpow_one,mul_comm (n:ℝ),
    Real.rpow_mul_natCast u.le]
  congr 1
  ring

theorem integrated_jump {m d:ℝ} {p e:S} (hm:0<m) (hd:0<d) (b:d≤‖p‖)
    (h:‖e‖≤1) (g:2≤n) (ε:ℝ):
    (∫⁻ a,∫⁻ z,ENNReal.ofReal ((L p^(1+ε)*‖Flight.ray p e z‖*exp (-a*‖p‖))^n) ∂levy m ∂visits)≤
      ENNReal.ofReal (lengthRate d n*allowance*L p^(1+n*ε)*(L p^15)⁻¹):=by
  have u:=L_pos p
  have v:=lengthRate_nn hd n
  let c:=lengthRate d n*L p^(1+n*ε)
  have r:0≤c:=by unfold c;positivity
  refine le_trans (lintegral_mono_ae (visit_full.mono fun a l=>at_height hm hd b h g l.1 ε)) ?_
  rw [←ofReal_integral_eq_lintegral_ofReal ((active p).const_mul c)
    (.of_forall fun a=>mul_nonneg r (exp_nonneg _)),integral_const_mul,←expected]
  apply ENNReal.ofReal_le_ofReal
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (decay p) r).trans_eq (by unfold c;ring)

end Visits
end Tower
end Model
end UV.OpticalMoment
