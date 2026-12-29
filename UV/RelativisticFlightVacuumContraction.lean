import UV.RelativisticFlightVacuumRemove

/-! Parseval with a fixed residual configuration. Distinct inputs with nonzero components select distinct pairs of matter and photon modes. The bound is independent of the residual cardinality. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {n:ℕ} {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (s:Residual n) {v:Probe n→E} (h:Orthonormal ℂ v)
include h

theorem component_small (a:fibres n):‖component s v a‖≤1:=by
  rw [component]
  split
  · rw [norm_smul,norm_sign,h.norm_eq_one,one_mul]
  rw [norm_zero];exact zero_le_one

theorem component_orthogonal {a b:fibres n} (w:a≠b):
    ⟪component s v a,component s v b⟫=0:=by
  unfold component
  split
  · rename_i ha
    split
    · rename_i hb
      rw [inner_smul_left,inner_smul_right,h.2 (fun t=>w (same_input ha.choose_spec hb.choose_spec t)),
        mul_zero,mul_zero]
    rw [inner_zero_right]
  rw [inner_zero_left]

theorem contract (x:Occupied n):‖gather s v x‖≤‖embed _ x‖:=by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜:=ℂ),
    norm_sq_eq_re_inner (𝕜:=ℂ)]
  change RCLike.re (⟪∑ a∈x.support,x a • component s v a,∑ a∈x.support,x a • component s v a⟫)≤_
  rw [resolve,sum_inner,sum_inner,map_sum,map_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [inner_sum,inner_sum,Finset.sum_eq_single_of_mem a ha,Finset.sum_eq_single_of_mem a ha]
  · rw [←norm_sq_eq_re_inner,←norm_sq_eq_re_inner,norm_smul,norm_smul,norm_atom,
      mul_one]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (component_small s h _)) _
  · intro b _ ne
    rw [inner_smul_left,inner_smul_right,basis_delta,if_neg ne.symm,mul_zero,mul_zero]
  intro b _ ne
  rw [inner_smul_left,inner_smul_right,component_orthogonal s h ne.symm,mul_zero,mul_zero]

end UV.WilsonForm.FlightVacuum
