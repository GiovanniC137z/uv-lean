import UV.LocalNormalSchur

/-! Continuous Bessel estimate for the translated normal packets. The constant is an integral over the full space, independent of the finite region. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {W:Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace Frame
variable {F:NormalField} (A:Frame F W) (D:Region)
variable (v:W)
variable [CompleteSpace W]

theorem coefficient:⟪v,A.vec D v⟫=(A.costSlot D v:ℂ):=by
  rw [vec,←integral_inner (A.U_i D v),costSlot,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [U,inner_smul_right,←inner_conj_symm]
  exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))

theorem bessel:(∫ x,‖⟪A.ξ x,v⟫‖^2 ∂D.μ)≤cost F*‖v‖^2:=by
  change A.costSlot D v≤_
  have h:0≤A.costSlot D v:=integral_nonneg (fun _=>sq_nonneg _)
  have e:=norm_inner_le_norm (𝕜:=ℂ) v (A.vec D v)
  rw [A.coefficient,Complex.norm_real,Real.norm_of_nonneg h] at e
  have s:=pow_le_pow_left₀ h e 2
  rw [mul_pow] at s
  have b:=s.trans (mul_le_mul_of_nonneg_left (A.schur D v) (sq_nonneg _))
  rcases h.eq_or_lt with g|g
  · rw [←g];exact mul_nonneg (cost_pos _) (sq_nonneg _)
  exact le_of_mul_le_mul_left (by linarith) g

end Frame
end UV.LocalNormal
