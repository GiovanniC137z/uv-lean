import UV.CriticalWilsonWickLaw
import UV.CriticalWilsonInsert

/-! Fixed Fourier tests include arbitrary finite products, sums, unit polarizations, both signed characters and real standing waves. External factors receive no harmonic damping. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
variable (D:ChordFrame)

structure Fourier (J:Sample→ℂ):Prop where
  meas:Measurable J
  words:Expansion (photon D) J

theorem fixed_one (c:ℂ):Fourier D (fun _=>c):=⟨measurable_const,expansion_constant _ c⟩

theorem fixed_leg (k:MeanZeroMode) (u:UnitVector V):Fourier D (leg D k u):=by
  refine ⟨?_,expansion_slot (photon D) (k,u)⟩
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (raw_meas D k u))).add
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (raw_meas D (reflectMode k) u)))

namespace Fourier
variable {D} {J K:Sample→ℂ}
theorem insert (h:Fourier D J):Insert J:=by
  obtain ⟨P,p⟩:=expansion_pow h.words 2
  refine ⟨h.meas,?_⟩
  simpa only [norm_pow] using
    (evaluate_form (f:=fun X=>J X^2) (photon_law D) P p).1.norm

theorem add (h:Fourier D J) (k:Fourier D K):Fourier D (fun X=>J X+K X):=
  ⟨h.meas.add k.meas,expansion_add h.words k.words⟩

theorem mul (h:Fourier D J) (k:Fourier D K):Fourier D (fun X=>J X*K X):=
  ⟨h.meas.mul k.meas,expansion_mul h.words k.words⟩

theorem pow (h:Fourier D J) (n:ℕ):Fourier D (fun X=>J X^n):=
  ⟨h.meas.pow_const n,expansion_pow h.words n⟩

theorem sum {I:Type} (s:Finset I) {f:I→Sample→ℂ} (h:∀ i∈s,Fourier D (f i)):
    Fourier D (fun X=>∑ i∈s,f i X):=
  ⟨Finset.measurable_sum s (fun i hi=>(h i hi).meas),expansion_sum s (fun i hi=>(h i hi).words)⟩

end Fourier

theorem fixed_real (k:MeanZeroMode) (u:UnitVector V):
    Fourier D (fun X=>(FlatPhoton.raw D k u X:ℂ)):=by
  have h:=( (fixed_one D (quadrature k false)).mul (fixed_leg D k u)).add
    ((fixed_one D (quadrature k true)).mul (fixed_leg D (reflectMode k) u))
  refine ⟨Complex.continuous_ofReal.measurable.comp (raw_meas D k u),
    expansion_eq h.words (fun X _=>?_)⟩
  unfold leg
  rw [reflect_twice]
  linear_combination
    -2 * (FlatPhoton.raw D k u X:ℂ) * quadrature_norm k -
      (FlatPhoton.raw D (reflectMode k) u X:ℂ) * (quadrature_cancel k).2


end UV.CriticalWilson
