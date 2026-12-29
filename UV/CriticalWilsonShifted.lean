import UV.CriticalWilsonSmeared
import UV.CriticalWilsonNorm
import UV.CriticalWilsonBackground
import UV.CriticalWilsonSolenoidal

/-! Real charge derivatives of the original shifted joint integral. The common denominator remains the unshifted vacuum, even when one amplitude moves the readout and inserts a linear photon probe simultaneously. -/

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
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground) (F:Family I)
local notation "Z" => (DepthPoint × Sample)
variable (a:B.Admitted G)

def under (n:ℕ) (x:E) (e:ℝ):=F.displaced (B.actualKernel v w G n e) x
def integrated (x:E) (e:ℝ):=∫ z:Z,B.under v w G F 0 x e z ∂totalLaw
def ratio (x:E) (e:ℝ):=B.integrated v w G F x e / B.vacuum G e

theorem at_source (x:E) (e:ℝ) (z:Z):
    B.under v w G F 0 x e z=
      (G.rho z.1 • B.rawSource v w z.1 (z.2+F.move x) e)*F.external x z.2:=by
  simp [under,Family.displaced,actualKernel]

theorem shift_derivative {n:ℕ} {e:ℝ} (p:B.RangeOrder G n ∨ (e=0 ∧ B.Admitted G)) (x:E):
    Integrable (B.under v w G F n x e) totalLaw ∧
    (∫ z:Z,B.under v w G F n x e z ∂totalLaw)=B.native v w G (F.change x) n e:=by
  have k:=F.shift_joint (B.tested v w G p) x
  exact ⟨k.1,k.2.trans (congrFun (B.represent_native v w G F.change n e).symm x)⟩

include a
theorem integrated_change:
    B.integrated v w G F=fun x=>B.value v w G (F.change x):=by
  let p:B.RangeOrder G 0:=Or.inl ⟨a,by decide⟩
  funext x e
  rw [integrated,(B.shift_derivative v w G F (e:=e) (Or.inl p) x).2,
    ←B.charge_native v w G p (F.lawful.insert x),iteratedDeriv_zero]

theorem ratio_change:B.ratio v w G F=fun x=>B.normalized v w G (F.change x):=by
  funext x e
  rw [ratio,B.integrated_change v w G F a,normalized]

theorem exchange_shift {n:ℕ} (p:B.RangeOrder G n) (x:E) (e:ℝ):
    Integrable (B.under v w G F n x e) totalLaw ∧
    iteratedDeriv n (B.integrated v w G F x) e=∫ z:Z,B.under v w G F n x e z ∂totalLaw:=by
  have d:=B.shift_derivative v w G F (e:=e) (Or.inl p) x
  rw [B.integrated_change v w G F a,d.2]
  exact ⟨d.1,B.charge_native v w G p (F.lawful.insert x) e⟩

def varied (L:List E) (x:E) (e:ℝ):=mixed L (fun y=>B.integrated v w G F y e) x
def relative (L:List E) (x:E) (e:ℝ):=mixed L (fun y=>B.ratio v w G F y e) x

theorem variation_change (L:List E) (x:E):
    B.varied v w G F L x=B.value v w G (varyMany L F.change x) ∧
    B.relative v w G F L x=B.normalized v w G (varyMany L F.change x):=by
  unfold varied relative
  rw [B.integrated_change v w G F a,B.ratio_change v w G F a]
  exact ⟨B.mixed_value v w G F.lawful a L x,B.mixed_normalized v w G F.lawful a L x⟩

end Chords
end UV.CriticalWilson
