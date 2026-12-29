import UV.PauliFierzClosure
import UV.PauliFierzEnergyBound

/-! Bounds on all components of the common graph norm. The estimate on the photon field depends only on the norm and the field-energy square root. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def softNorm (i:Fin 3):=√(soft (B.g x i))
theorem ann_control (i:Fin 3) (z:D):
    ‖(B.smear x i).down.op z‖≤B.softNorm x i * ‖root_symbol.action.op z‖:=by
  have a:= (B.smear x i).ann_estimate (vector_soft B.d x.1.property x.2.property.le i) z
  have k:0≤soft (B.g x i):=integral_nonneg fun _=>div_nonneg (sq_nonneg _) (freq_nn _)
  refine (sqrt_sq (norm_nonneg _)).symm.le.trans ((sqrt_le_sqrt a).trans_eq ?_)
  rw [sqrt_mul k,sqrt_sq (norm_nonneg _)]
  rfl

theorem potential_control (i:Fin 3) (z:D):
    ‖B.potential x i z‖≤2*B.softNorm x i*‖root_symbol.action.op z‖ +
      √(gamma x.1 x.2)*‖z‖:=by
  have h:=(B.smear x i).creation_square z
  have v:gram (B.g x i) (B.g x i)=gamma x.1 x.2:=
    (gram_vector B.d x.1.property x.2.property.le i i).trans (if_pos rfl)
  rw [v] at h
  have t:‖(B.smear x i).up.op z‖≤‖(B.smear x i).down.op z‖ + √(gamma x.1 x.2)*‖z‖:=by
    have u:(√(gamma x.1 x.2)*‖z‖)^2=gamma x.1 x.2*‖z‖^2:=by
      rw [mul_pow,sq_sqrt (gamma_pos x.1.property x.2.property.le).le]
    have k:=norm_nonneg ((B.smear x i).down.op z)
    have l:=mul_nonneg (sqrt_nonneg (gamma x.1 x.2)) (norm_nonneg z)
    nlinarith [mul_nonneg k l]
  rw [potential,LinearMap.add_apply]
  exact (norm_add_le _ _).trans (by linarith [B.ann_control x i z])

theorem piece_le (z:D) (i:Row) : ‖B.piece x e i z‖≤‖B.feature x e z‖:=
  PiLp.norm_apply_le (B.feature x e z) i

theorem root_le (z:D) : ‖root_symbol.action.op z‖≤‖B.feature x e z‖:= B.piece_le x e z (some none)

theorem particle_le (z:D) : ‖z‖≤(√(B.shift x e))⁻¹*‖B.feature x e z‖:=by
  apply (le_inv_mul_iff₀ (sqrt_pos.mpr (B.shift_pos x e))).mpr
  have h:=B.piece_le x e z none
  rw [piece,LinearMap.smul_apply,LinearMap.id_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)] at h
  exact h

theorem velocity_le (z:D) (i:Fin 3):
    ‖B.velocity x e i z‖≤(√B.scale)⁻¹*‖B.feature x e z‖:=by
  apply (le_inv_mul_iff₀ (sqrt_pos.mpr B.scale_pos)).mpr
  have h:=B.piece_le x e z (some (some i))
  rw [piece,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)] at h
  exact h

end Charge

end UV.PauliFierz
