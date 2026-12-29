import UV.MagneticConversionClosure
import UV.CompletionRootMagneticInverseFourier
import UV.CompletionRootMagneticTraceFromRows
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Inverse Fourier waves with the physical wave-number convention and Lebesgue measure divided by (2π)³. No change to the momentum threshold is hidden in a cycles normalization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
open scoped SchwartzMap
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]


abbrev mom:=physicalMomentumMeasure S
def osc (k c:S):=phase (inner ℝ k c)
@[simp] theorem osc_norm (k c:S):‖osc k c‖=1:=phase_norm _
theorem osc_cont:Continuous (fun p:S×S=>osc p.1 p.2):=by unfold osc phase;fun_prop

def back (f:S→V) (c:S):V:=∫ k,osc k c • f k ∂mom

omit [CompleteSpace V] in
theorem osc_mem {f:S→V} (h:Integrable f mom) (c:S):
    Integrable (fun k=>osc k c • f k) mom:=by
  refine h.norm.mono' ?_ (.of_forall fun k=>by simp [norm_smul])
  exact (show Continuous (fun k=>osc k c) by unfold osc phase;fun_prop).aestronglyMeasurable.smul h.1

omit [CompleteSpace V] in
theorem back_cont {f:S→V} (h:Integrable f mom):Continuous (back f):=by
  refine continuous_of_dominated (bound:=fun k=>‖f k‖) (fun c=>(osc_mem h c).1)
    (fun c=>.of_forall fun k=>by simp [norm_smul]) h.norm (.of_forall fun k=>?_)
  unfold osc phase;fun_prop

theorem back_pair {f:S→ℂ} (h:Integrable f mom) (g:𝓢(S,ℂ)):
    (∫ x,conj (g x)*back f x) = ∫ k,conj (physicalFourierIntegral g k)*f k ∂mom:=by
  have p:Integrable (fun z:S×S=>conj (g z.1)*(osc z.2 z.1*f z.2))
      (volume.prod mom):=by
    refine (g.integrable.norm.mul_prod h.norm).mono' ?_ (.of_forall fun z=>by simp)
    exact ((g.continuous.comp continuous_fst).star.aestronglyMeasurable).mul
      (((osc_cont.comp continuous_swap).aestronglyMeasurable).mul h.1.comp_snd)
  simp only [back,smul_eq_mul,←integral_const_mul,physicalFourierIntegral,←integral_conj,
    ←integral_mul_const]
  rw [integral_integral_swap p]
  refine integral_congr_ae (.of_forall fun k=>integral_congr_ae (.of_forall fun x=>?_))
  dsimp only
  rw [map_mul,show conj (Complex.exp (-((inner ℝ x k:ℝ):ℂ)*Complex.I))=osc k x by
    rw [←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,neg_mul_neg,
      real_inner_comm];rfl]
  ring


end UV.Conversion
