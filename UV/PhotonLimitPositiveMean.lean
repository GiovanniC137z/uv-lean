import UV.PhotonLimitToeplitz

/-! Every ordinary probability law tests a positive stationary kernel nonnegatively, by independent replicas. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


variable {F:ℝ→ℝ} (h:Station F)

include h
theorem Station.mean (μ:Measure ℝ) [IsProbabilityMeasure μ]:
    0≤∫ x,F (x.2-x.1) ∂μ.prod μ:=by
  let K (_ _:Unit) (x:ℝ×ℝ):ℂ:=(F (x.2-x.1):ℂ)
  obtain ⟨M,b⟩:=h.bounded
  have c:Continuous (fun x:ℝ×ℝ=>F (x.2-x.1)):=h.con.comp (continuous_snd.sub continuous_fst)
  have a:=replicas_good μ K (fun _ _=>(Complex.continuous_ofReal.comp c).measurable)
    (fun _ _=>⟨M,fun x=>by simpa [K,Real.norm_eq_abs] using b (x.2-x.1)⟩)
    (fun n x=>by
      have t:=h.complexify (fun i:Unit×Fin n=> -x i.2)
      simpa only [K,neg_sub_neg] using t)
  have e:=(a (fun _=>1)).1
  simpa [Replicas.main,K,integral_complex_ofReal] using e

end Spectral
end UV.PhotonLimit
