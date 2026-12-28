import UV.OpticalEndpointQuotientOrbit

/-! Evaluate the dressed Wick word on a gauge orbit before any sums or integrations. All signs, matter exchanges and multiplication on the contragredient branch survive transport. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock UV.OmegaPolarization UV.FermionWick UV.MovingGauss
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

namespace Contraction

variable {Ω : Type} (D : Contraction L Ω)

def probed (v u : Ω→D.ports→ℂ) : Contraction L Ω :=
  {D with ket:=fun x k=>u x k • D.ket x k, row:=fun x k=>conj (v x k) • D.row x k}

def dressed (J : L ≃ₗᵢ[ℂ] R) (v u : Ω→D.ports→ℂ) (p : Ω→D.ports→ℝ) (x : Ω) :=
  let U:=polarized (intertwiner J).toLinearEquiv
  let G:=fun i j=>U.symm.dualMap (D.row x i) (U (D.ket x j))
  let E:=fun i j=>conj (MovingGauss.phase (p x i)*v x i)*
    ((MovingGauss.phase (p x i)*G i j*MovingGauss.phase (-p x j))*
      (MovingGauss.phase (p x j)*u x j))
  D.scalar x*((D.edges x).map (edgeWeight E)).prod

theorem dressed_value (J : L ≃ₗᵢ[ℂ] R) (v u : Ω→D.ports→ℂ) (p : Ω→D.ports→ℝ) :
    D.dressed J v u p=(D.probed v u).source := by
  funext x
  simp only [dressed,dressed_endpoint_matrix,LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply,
    probed,source,graph,LinearMap.smul_apply,map_smul,smul_eq_mul]
  simp only [mul_left_comm,mul_comm]

theorem transverse_value (J : L ≃ₗᵢ[ℂ] R) (v u : Ω→D.ports→ℂ) (p : Ω→D.ports→ℝ) :
    D.dressed J v u p=(D.probed v u).chiral J := by
  rw [D.dressed_value,(D.probed v u).signed]

theorem unchanged_edges (J : L ≃ₗᵢ[ℂ] R) (p : Ω→D.ports→ℝ) :
    D.dressed J (fun _ _=>1) (fun _ _=>1) p=D.source := by
  rw [D.dressed_value]
  simp only [probed,map_one,one_smul]

end Contraction

end Model

end UV.OpticalMoment
