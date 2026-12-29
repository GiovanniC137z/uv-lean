import UV.PhotonLimitDetector
import UV.PhotonLimitInterp

/-! Exact counting of the two equal contributions in a signed reciprocal pair and the normalization of the real Fourier integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable {S:Cell} {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A:Input→L[ℝ] H}

open Mesh
theorem signal_rev (S:Cell) (y w:Spatial) (s:ℝ) (k:Mode):
    S.signal y w s (rev k)=S.signal y w s k:=by rw [Cell.signal,Cell.signal,spot,spot,factor_rev,pair_rev]

theorem Invariant.counted (h:Invariant S A) (k:Mode) (x y v w:Spatial) (t s:ℝ):
    ⟪A (S.signal x v t k),A (S.sensor y w s)⟫=
      2*S.factor k^2*⟪A (S.spot k x v t),A (S.spot k y w s)⟫:=by
  classical
  have g:=((S.signal_sum y w s).hasSum.mapL A).mapL (innerSL ℝ (A (S.signal x v t k)))
  change HasSum (fun l=>⟪A (S.signal x v t k),A (S.signal y w s l)⟫)
    ⟪A (S.signal x v t k),A (S.sensor y w s)⟫ at g
  rw [←g.tsum_eq,tsum_eq_sum (s:={rev k,k})]
  · rw [Finset.sum_pair (distinct k),signal_rev]
    simp only [Cell.signal,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  intro l e
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at e
  simp only [Cell.signal,map_smul,real_inner_smul_left,real_inner_smul_right,
    h.off e.2 e.1,mul_zero]

theorem factor_sq (S:Cell) (k:Mode):
    2*S.factor k^2/freq S.R k=(1/S.R)^3*fuel (p S.R k):=by
  rw [factor,div_pow,mul_pow,unitMass,inv_pow,sq_sqrt (vol_pos S.pos).le,vol_eq S.pos,
    side,fuel,Mesh.coeff,freq]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem phase_cos (R:ℝ) (k:Mode) (x:Spatial):
    (Vacuum.harmonic R k x).re=cos ⟪p R k,x⟫:=by
  rw [Vacuum.harmonic,spatialWave,mul_comm,Complex.exp_ofReal_mul_I_re]


end Cell
end UV.PhotonLimit
