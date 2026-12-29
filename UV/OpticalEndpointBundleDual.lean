import UV.OpticalEndpointArbitraryReality

/-! Analytic continuation of the conjugate identity from traces. No smallness condition survives in the determinant identity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic

open AllStrength SlabKernel UV.ExpandedFredholm
variable {H I:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b:HilbertBasis I ℂ H) (V U:H→L[ℂ] H)
variable [DecidableEq I]
    (hv:Summable (fun i=>‖V (b i)‖^2)) (hu:Summable (fun i=>‖U (b i)‖^2))
    (P Q:H→L[ℂ]H) (ha:Summable (fun i=>‖P (b i)‖^2)) (hd:Summable (fun i=>‖Q (b i)‖^2))
    (ht:∀ n,schurCycleTrace b P Q n=conj (schurCycleTrace b V U n))
include hv hu ha hd ht


theorem dual_characteristic (w:ℂ) :
    characteristic b P Q w=conj (characteristic b V U (conj w)) := by
  let v:=fun i=>V.adjoint (b i)
  let u:=fun i=>U (b i)
  let R:=fun z:ℂ=>schurNuclearDet u (fun i=>z • v i)
  have a:Summable (fun i=>‖v i‖*‖u i‖):=(nuclear_product b V U hv hu).1
  have d:Summable (fun i=>‖u i‖*‖v i‖):=by simpa only [mul_comm] using a
  have A:AnalyticOnNhd ℂ (characteristic b P Q) univ:=
    fun z _=>nuclear_det_analyticAt _ _ (nuclear_product b P Q ha hd).1 z
  have B:AnalyticOnNhd ℂ R univ:=fun z _=>nuclear_det_analyticAt u v d z
  have rc (z:ℂ) : R z=conj (characteristic b V U (conj z)) := by
    rw [characteristic,nuclear_det_conj_coupling,starRingEnd_self_apply]
  rw [←rc]
  refine congrFun (A.eq_of_eventuallyEq B (z₀:=0) ?_) w
  have sm:∀ᶠ z:ℂ in 𝓝 0, ‖V‖*(‖z‖*‖U‖)<1 := by
    have c:Continuous (fun z:ℂ=>‖V‖*(‖z‖*‖U‖)):=by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simp))
  have dm:∀ᶠ z:ℂ in 𝓝 0, ‖P‖*(‖z‖*‖Q‖)<1 := by
    have c:Continuous (fun z:ℂ=>‖P‖*(‖z‖*‖Q‖)):=by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [sm,dm] with z hz dz
  rw [rc,characteristic_series b P Q ha hd dz,characteristic_series b V U hv hu
    (show ‖V‖*(‖conj z‖*‖U‖)<1 by rwa [Complex.norm_conj]),←Complex.exp_conj]
  simp only [map_neg,Complex.conj_tsum,map_div₀,map_mul,map_pow,map_add,map_natCast,
    map_one,starRingEnd_self_apply,←ht]



end Magnetic

end UV.OpticalMoment
