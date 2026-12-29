import UV.CriticalWilsonLift

/-! Divergence-free smooth periodic test fields give transverse Fourier data on every locked lattice. The zero mode is removed before harmonic extension. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawIdentity
local notation "Slot" => ModeSlot 4
local notation "μ" => commonGaussian 4
variable {Y:Data} {k:MeanZeroMode}
variable {D}

namespace Test
variable (f:Test D)

def div (x:V):ℝ:=∑ i:Fin 4,fderiv ℝ f.field x (osAxis i).val i

theorem derivative_component (x:V) (i:Fin 4):direction (f.component i) (osAxis i).val x=
    (fderiv ℝ f.field x (osAxis i).val i:ℂ):=by
  let g:V→L[ℝ] ℂ:=Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have h:=g.hasFDerivAt.comp x (f.smooth.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (g ∘ f.field) x _=_
  rw [h.fderiv];rfl

theorem div_frequency (k:TorusMode):
    coeff D (fun x=>(f.div x:ℂ)) k=
      (-Complex.I)*∑ i,(D.mom k i:ℂ)*coeff D (f.component i) k:=by
  have a (i:Fin 4):coeff D (direction (f.component i) (osAxis i).val) k=
      (-Complex.I)*((D.mom k i:ℂ)*coeff D (f.component i) k):=by
    have b:=(f.smooth_component i).shifted (osAxis i).val k
    simp_rw [fun t:ℝ=>(f.smooth_component i).moved (t • (osAxis i).val) k] at b
    rw [b.unique ((character_change (D.mom k) _).mul_const (coeff D (f.component i) k)),axis_val]
    ring
  have d (i:Fin 4):Integrable (fun x=>phase (D.mom k) x*direction
      (f.component i) (osAxis i).val x) (HeatLinkMarks.cellVolume D.basis):=by
    simpa only [add_zero] using ((f.smooth_component i).dir (osAxis i).val).finite 0 k
  rw [Finset.mul_sum]
  simp_rw [←a]
  unfold coeff
  rw [←integral_finset_sum _ (fun i _=>d i)]
  simp only [div,Complex.ofReal_sum,Finset.mul_sum,derivative_component]

theorem divergence_free (a:∀ x,f.div x=0):Transverse D f.spectrum:=by
  have d (k:TorusMode):∑ i,(D.mom k i:ℂ)*coeff D (f.component i) k=0:=by
    have b:=f.div_frequency k
    rw [show (fun x=>(f.div x:ℂ))=(fun _=>0) by simp [a]] at b
    simpa [coeff] using b.symm
  intro k
  have e:=d (reflectMode k)
  simp only [mom_neg,PiLp.neg_apply,Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib,neg_eq_zero] at e
  apply Complex.ofReal_injective
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Complex.ofReal_sum,Complex.ofReal_mul,
    standing,Complex.ofReal_zero]
  calc
    _ = ((cellSize D.basis)⁻¹:ℝ)*
        (quadrature k true*∑ i,(D.mom k i:ℂ)*coeff D (f.component i) k+
        quadrature k false*∑ i,(D.mom k i:ℂ)*coeff D (f.component i) (reflectMode k)):=by
        simp only [Finset.mul_sum,mul_add,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro i _
        ring
    _ = _:=by rw [d k,e];ring

end Test

end Modes
end UV.CriticalWilson
