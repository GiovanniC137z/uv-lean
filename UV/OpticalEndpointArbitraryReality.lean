import UV.OpticalEndpointArbitraryAnalytic

/-! The two conjugate entire functions coincide by their small-coupling expansions. The positive real ray cannot change sign in the absence of zero modes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open SlabKernel UV.ExpandedFredholm
variable {H I:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b:HilbertBasis I ℂ H) (V U:H→L[ℂ] H)
variable [DecidableEq I]
    (hv:Summable (fun i=>‖V (b i)‖^2)) (hu:Summable (fun i=>‖U (b i)‖^2))
    (ht:∀ n,schurCycleTrace b V U n=conj (schurCycleTrace b V U n))
include hv hu ht


theorem characteristic_reflect (w:ℂ) :
    characteristic b V U w=conj (characteristic b V U (conj w)) := by
  let v:=fun i=>V.adjoint (b i)
  let u:=fun i=>U (b i)
  let R:=fun z:ℂ=>schurNuclearDet u (fun i=>z • v i)
  have a:Summable (fun i=>‖v i‖*‖u i‖):=(nuclear_product b V U hv hu).1
  have d:Summable (fun i=>‖u i‖*‖v i‖):=by simpa only [mul_comm] using a
  have A:AnalyticOnNhd ℂ (characteristic b V U) univ:=fun z _=>nuclear_det_analyticAt v u a z
  have B:AnalyticOnNhd ℂ R univ:=fun z _=>nuclear_det_analyticAt u v d z
  have rc (z:ℂ) : R z=conj (characteristic b V U (conj z)) := by
    rw [characteristic,nuclear_det_conj_coupling,starRingEnd_self_apply]
  rw [←rc]
  refine congrFun (A.eq_of_eventuallyEq B (z₀:=0) ?_) w
  have sm:∀ᶠ z:ℂ in 𝓝 0, ‖V‖*(‖z‖*‖U‖)<1 := by
    have c:Continuous (fun z:ℂ=>‖V‖*(‖z‖*‖U‖)):=by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [sm] with z hz
  rw [rc,characteristic_series b V U hv hu hz,characteristic_series b V U hv hu
    (show ‖V‖*(‖conj z‖*‖U‖)<1 by rwa [Complex.norm_conj]),←Complex.exp_conj]
  simp only [map_neg,Complex.conj_tsum,map_div₀,map_mul,map_pow,map_add,map_natCast,
    map_one,starRingEnd_self_apply,←ht]

theorem characteristic_im (r:ℝ) : (characteristic b V U r).im=0 := by
  have a:=characteristic_reflect b V U hv hu ht r
  rw [Complex.conj_ofReal] at a
  have e:=congrArg Complex.im a
  rw [Complex.conj_im] at e
  linarith

theorem characteristic_pos
    (hi:∀ r:ℝ,0≤r→Function.Injective (fun x=>x-(r:ℂ) • U (V x))) :
    0<(schurNuclearDet (fun i=>V.adjoint (b i)) (fun i=>U (b i))).re := by
  let F:=fun r:ℝ=>(characteristic b V U r).re
  have c:Continuous F:=Complex.continuous_re.comp
    ((nuclear_det_differentiable _ _ (nuclear_product b V U hv hu).1).continuous.comp
      Complex.continuous_ofReal)
  have z:F 0=1:=by simp only [F,Complex.ofReal_zero,characteristic,nuclear_det_zero,Complex.one_re]
  suffices h:0<F 1 by simpa only [F,Complex.ofReal_one,characteristic,one_smul] using h
  by_contra! h
  obtain ⟨r,hr,e⟩:=intermediate_value_Icc' zero_le_one c.continuousOn
    (show (0:ℝ)∈Icc (F 1) (F 0) from ⟨h,by rw [z];exact zero_le_one⟩)
  exact characteristic_nonzero b V U hv hu r (hi r hr.1)
    (Complex.ext e (characteristic_im b V U hv hu ht r))


end AllStrength

end UV.OpticalMoment
