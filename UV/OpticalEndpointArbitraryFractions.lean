import UV.OpticalEndpointArbitraryInsertion

/-! Removing the last marked heat component leaves precisely the original independent Wilson fractions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.FixedShell UV.FurtherOptical UV.ExpandedFredholm Clifford
open scoped Matrix Matrix.Norms.L2Operator

theorem remove_last {n:ℕ} (f:(Fin n→ℝ)→ℝ) :
    (∫ s:Fin (n+1)→ℝ,f (s ∘ Fin.castSucc) ∂twoBandPathFractions (n+1))=
    ∫ s,f s ∂twoBandPathFractions n := by
  let μ:=(volume:Measure ℝ).restrict (Icc 0 1)
  letI : IsProbabilityMeasure μ:=⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc];norm_num⟩
  have a:=(measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) (Fin.last n)).symm
  calc
    _ = ∫ z:ℝ × (Fin n→ℝ),f z.2 ∂μ.prod (twoBandPathFractions n) := by
      refine (a.integral_comp' (fun s:Fin (n+1)→ℝ=>f (s ∘ Fin.castSucc))).symm.trans ?_
      apply integral_congr_ae
      refine ae_of_all _ fun z=>congrArg f (funext fun i=>?_)
      simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_last,Fin.snoc_castSucc,cast_eq]
    _=_:=by rw [integral_fun_snd f,show μ.real univ=1 by simp [Measure.real],one_smul]

theorem remove_last_momentum {n:ℕ} (q:Fin n→Spatial) (s:Fin (n+1)→ℝ) :
    (∑ i,s i • (Fin.snoc q 0) i)= ∑ j,(s ∘ Fin.castSucc) j • q j := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,smul_zero,add_zero,Function.comp_apply]


end AllStrength

end UV.OpticalMoment
