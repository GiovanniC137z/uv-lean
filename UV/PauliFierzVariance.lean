import UV.PauliFierzVacuumPrice
import UV.PauliFierzMixTest

/-! Depth mixtures have the sum of within-fibre variance and squared displacement of the fibre means from any common center, including the true mean. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

theorem second_center (c:ℝ):
    Integrable (fun q=>(q-c)^2) (B.ρ x e) ∧
    (∫ q,(q-c)^2 ∂B.ρ x e)=‖B.H x e v - c • v‖^2:=by
  have h:=Spectral.second (B.R_sa x e) (B.vacuumImage x e) (B.R_dense x e) c
  rw [on_image,vacuumImage,←Complex.coe_smul,←map_smul,←map_sub,embed_norm,Complex.coe_smul] at h
  exact h

theorem bias (c:ℝ) : ‖B.H x e v - c • v‖^2=B.variance x e+(B.mean x e-c)^2:=by
  rw [←(B.second_center x e c).2]
  let f:=fun q:ℝ=>(q-B.mean x e)^2
  have b:= (B.rho_first x e).1.const_mul (2*(B.mean x e-c))
  have a:= (B.rho_center x e).1
  simp_rw [show ∀ q:ℝ,(q-c)^2=f q+2*(B.mean x e-c)*q+(c^2-B.mean x e^2) from
    fun q=>by unfold f;ring]
  unfold f
  have ab:Integrable (fun q=>(q-B.mean x e)^2+2*(B.mean x e-c)*q) (B.ρ x e):=a.add b
  rw [integral_add ab (integrable_const (c^2-B.mean x e^2)),integral_add a b,integral_const_mul,
    (B.rho_first x e).2,(B.rho_center x e).2,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  ring

variable (L:Law)
theorem mixed_first :
    Integrable (fun z:ℝ=>z) (B.mixed e L) ∧
    Integrable (fun r=>B.mean (L.slot r) e) L.ν ∧
    (∫ z,z ∂B.mixed e L)=∫ r,B.mean (L.slot r) e ∂L.ν:=
  B.mixed_test e L (fun z=>z) measurable_id (fun _ h=>B.rest.le.trans h)
    (fun y=>(B.rho_first y e).1) _ (fun y=>(B.rho_first y e).2) (B.price_mean e)

theorem mixed_second (c:ℝ):
    Integrable (fun z=>(z-c)^2) (B.mixed e L) ∧
    Integrable (fun r=>B.variance (L.slot r) e+(B.mean (L.slot r) e-c)^2) L.ν ∧
    (∫ z,(z-c)^2 ∂B.mixed e L)=∫ r,B.variance (L.slot r) e+(B.mean (L.slot r) e-c)^2 ∂L.ν:=by
  simpa only [bias] using B.mixed_test e L (fun z=>(z-c)^2) (by fun_prop)
    (fun _ _=>sq_nonneg _) (fun y=>(B.second_center y e c).1) _
    (fun y=>(B.second_center y e c).2) (B.price_second e c)

end Charge

end UV.PauliFierz
