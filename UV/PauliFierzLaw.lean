import UV.PauliFierzResolvent
import UV.PauliFierzExpectation
import UV.PauliFierzHeat

/-! The actual vacuum spectral measure at every depth and charge. Time is allowed to vanish. The rest-energy lower bound is independent of all fibre parameters. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

open Spectral
def vacuumImage := embed (B.H x e v)
def ρ := energyLaw (B.R_sa x e) (B.vacuumImage x e)
def T := heat (B.R x e)
def transfer (t:ℝ):=⟪embed v,B.T x e t (embed v)⟫.re

theorem on_image : B.R x e (B.vacuumImage x e)=embed v:=B.R_core x e v

instance rho_prob : IsProbabilityMeasure (B.ρ x e):=by
  apply prob (B.R_sa x e) (B.vacuumImage x e) (B.R_dense x e)
  rw [on_image,embed_norm,v_norm]

theorem rho_above : ∀ᵐ E ∂B.ρ x e,B.M≤E :=
  above _ _ B.rest (B.R_positive x e) (B.R_norm x e)

theorem rho_heat {t:ℝ} (h:0≤t) :
    Integrable (fun E=>exp (-t*E)) (B.ρ x e) ∧
    (∫ E,exp (-t*E) ∂B.ρ x e)=B.transfer x e t:=by
  have b:=law_heat (B.R_sa x e) (B.vacuumImage x e) (B.R_positive x e) (B.R_dense x e) h
  rw [on_image] at b
  exact b

theorem rho_first :
    Integrable (fun E:ℝ=>E) (B.ρ x e) ∧ (∫ E,E ∂B.ρ x e)=B.mean x e:=by
  have b:=Spectral.first (B.R_sa x e) (B.vacuumImage x e) (B.R_dense x e)
  rw [on_image] at b
  exact ⟨b.1,b.2.trans (B.expectation x e)⟩

theorem rho_center :
    Integrable (fun E=>(E-B.mean x e)^2) (B.ρ x e) ∧
    (∫ E,(E-B.mean x e)^2 ∂B.ρ x e)=B.variance x e:=by
  have b:=Spectral.second (B.R_sa x e) (B.vacuumImage x e) (B.R_dense x e) (B.mean x e)
  rw [on_image,vacuumImage,←Complex.coe_smul,←map_smul,←map_sub,embed_norm,Complex.coe_smul,
    centered] at b
  exact b

end Charge

end UV.PauliFierz
