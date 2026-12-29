import UV.CriticalWilsonFamily

/-! Differentiate the translated density and the translated linear source together. At zero amplitudes the boundary letters remain undamped at every derivative order. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical
open UV.HeatLinkProbe
local notation "μ" => commonGaussian 4
local notation "Slot" => ModeSlot 4
open Tame
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
namespace Family
variable (F:Family I)

def carries (A:(Sample→ℝ)→Prop):Prop:=∀ i,A (linear (F.H i)) ∧ A (linear (F.P i))
def supports (Z:Sample→ℝ):Prop:=∃ i,Z=linear (F.H i) ∨ Z=linear (F.P i)

omit [Fintype I] in
theorem all_supports:F.carries F.supports:=
  fun i=>⟨⟨i,Or.inl rfl⟩,⟨i,Or.inr rfl⟩⟩

theorem variation {A:(Sample→ℝ)→Prop} (a:F.carries A):Variation A F.change:=by
  have e:F.change=fun x X=>
      (Complex.exp (-(shiftNorm (F.move x):ℂ))*
        ∏ i,Complex.exp ((2*(x i:ℂ))*linear (F.H i) X)) *
      (F.compensate x * ∏ i,Complex.exp (F.amplitude i x*linear (F.P i) X)):=by
    funext x X
    rw [change,density_eq,external]
  rw [e]
  have d (i:I):ContDiff ℝ ∞ (fun x:E=>2*(x i:ℂ)):=
    contDiff_const.mul (include_real (f:=fun x:E=>x i) (by fun_prop))
  exact ((Variation.scalar _ F.norm_smooth).mul (Variation.prod Finset.univ
    (f:=fun i x X=>Complex.exp ((2*(x i:ℂ))*linear (F.H i) X))
    (fun i=>Variation.tilt _ (d i) (by simp) _ (F.shift i).signal (a i).1))).mul
    ((Variation.scalar _ F.compensate_smooth).mul (Variation.prod Finset.univ
      (f:=fun i x X=>Complex.exp (F.amplitude i x*linear (F.P i) X))
      (fun i=>Variation.tilt _ (F.amp_smooth i) (by simp [amplitude]) _ (F.probe i).signal (a i).2)))

theorem lawful:Variation F.supports F.change:=F.variation F.all_supports

def Fixed (D:ChordFrame):Prop:=F.carries (fun Y=>Fourier D (fun X=>(Y X:ℂ)))

theorem fixed_variations {D:ChordFrame} (a:F.Fixed D) (l:List E):
    Fourier D (varyMany l F.change 0):=
  ((F.variation a).many l).fixed fun _ p=>p

theorem source_unchanged (X:Sample):F.change 0 X=1:=by
  have e:F.move 0=0:=by simp [move,mix]
  simp [change,compensate,external,e,shiftDensity,shiftNorm,linear,amplitude]

theorem shift_meas (x:E):Measurable (shiftDensity (F.move x) (linear (F.move x))):=
  (((F.move_ok x).meas.const_mul 2).sub_const _).exp

end Family
end UV.CriticalWilson
