import UV.OpticalEndpointFormDensity

/-! One column of the full Gauss square is bounded independently of the Fourier shift and of the testing vector. No diagonal self term is deleted. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]

variable (σ:K≃K) (s:K→ℝ)
def price (y:Test K Γ):ℝ:=(2*(active y).card)*((active y).card*‖embed _ y‖)

theorem price_nn (y:Test K Γ):0≤price y:=by unfold price;positivity

theorem fixed_column (hs:∀ i,|s i|≤1) (x y:Test K Γ):
    ‖⟪density σ s x,density σ s y⟫‖≤price y*‖embed _ x‖:=by
  let F:=active y ∪ (active y).image σ.symm
  have a:(F.card:ℝ)≤2*(active y).card:=by
    rw [two_mul,←Nat.cast_add]
    exact Nat.cast_le.mpr ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _))
  have z:∑ i∈active x ∩ F,⟪jump σ s i x,density σ s y⟫=
      ⟪density σ s x,density σ s y⟫:=by
    rw [density_sum σ s x,sum_inner]
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hx h
    have b:i∉F:=fun hi=>h (Finset.mem_inter.mpr ⟨hx,hi⟩)
    rw [jump,inner_smul_left,←occupation_adjoint,ContinuousLinearMap.adjoint_inner_left,
      outside σ s y b,inner_zero_right,mul_zero]
  rw [←z]
  have d:((active x ∩ F).card:ℝ)≤2*(active y).card:=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans a
  calc
    _≤∑ _i∈active x ∩ F, (active y).card*‖embed _ y‖*‖embed _ x‖:=by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _=>?_ )
      rw [mul_comm _ ‖embed _ x‖]
      exact (norm_inner_le_norm ..).trans
        (mul_le_mul (jump_bound σ s hs i x) (density_bound σ s hs y) (norm_nonneg _) (norm_nonneg _))
    _≤_:=by
      rw [Finset.sum_const,nsmul_eq_mul,price,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d (by positivity)) (norm_nonneg _)

end Band

end UV.WilsonForm
