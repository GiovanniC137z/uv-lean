import UV.RelativisticFlightTransfer
import UV.RelativisticFlightTemporal
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Pass from an even-moment estimate to every finite real exponent on the common probability space, including a vanishing envelope. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

theorem finite_even {p:ℝ≥0∞} (h:p≠⊤):
    ∃ n:ℕ,0<n ∧ p≤((2*n:ℕ):ℝ≥0∞):=by
  obtain ⟨n,l⟩:=exists_nat_gt p.toReal
  refine ⟨n+1,by omega,?_⟩
  rw [←ENNReal.toReal_le_toReal h (by finiteness),ENNReal.toReal_natCast]
  exact l.le.trans (by exact_mod_cast show n≤2*(n+1) by omega)

theorem lp_from_even {Y:Type} [MeasurableSpace Y] {μ:Measure Y} [IsProbabilityMeasure μ]
    {f:Y→ℂ} (e:Measurable f) {n:ℕ} (hn:0<n) {p:ℝ≥0∞} (h:p≤n)
    {C B:ℝ} (a:0≤C) (b:0≤B)
    (g:(∫⁻ y,‖f y‖ₑ^n ∂μ)≤ENNReal.ofReal (C*B^n)):
    eLpNorm f p μ≤ENNReal.ofReal ((1+C)*B):=by
  refine (eLpNorm_le_eLpNorm_of_exponent_le h e.aestronglyMeasurable).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by finiteness),
    ENNReal.toReal_natCast,one_div]
  simp_rw [ENNReal.rpow_natCast]
  refine le_trans (b:=(ENNReal.ofReal ((1+C)*B)^n)^((n:ℝ)⁻¹)) ?_
    (ENNReal.pow_rpow_inv_natCast hn.ne' _).le
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [←ENNReal.ofReal_pow (by positivity),mul_pow]
  exact g.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
      (le_add_of_nonneg_right a) hn.ne')) (pow_nonneg b _)))

theorem length_damping {a:ℝ} (h:0<a) (p:S) {n:ℕ} (hn:2≤n):
    L p*exp (-((n:ℝ)*a*‖p‖/2))≤1+a⁻¹:=by
  have b:2≤(n:ℝ):=by exact_mod_cast hn
  have r:0≤a*‖p‖:=by positivity
  have k:=exp_le_exp.mpr (show -((n:ℝ)*a*‖p‖/2)≤ -(a*‖p‖) by
    nlinarith [mul_le_mul_of_nonneg_right b r])
  refine (mul_le_mul_of_nonneg_left k (L_pos _).le).trans ?_
  rw [L,add_mul,one_mul]
  refine add_le_add (exp_le_one_iff.mpr (neg_nonpos.mpr r)) ?_
  rw [←one_div,le_div_iff₀ h,mul_comm _ a,←mul_assoc]
  exact damp_one _


end UV.Flight
