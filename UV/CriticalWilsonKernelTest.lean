import UV.CriticalWilsonMixed
import UV.CriticalWilsonOrdinary

/-! A single scalar integrand acts on every L² Maxwell insertion. At the origin that integrand is absolutely integrable at every charge order, independently of the available differentiability range. -/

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
variable {A:(Sample→ℝ)→Prop} {J K:(I→ℝ)→Sample→ℂ}
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground) (h:Variation A J)
local notation "ν" => (volume:Measure DepthPoint)

def actualKernel (n:ℕ) (e:ℝ) (z:DepthPoint × Sample):=
  G.rho z.1 • iteratedDeriv n (B.rawSource v w z.1 z.2) e

theorem actual_times (Y:Sample→ℂ) (n:ℕ) (e:ℝ) (z:DepthPoint × Sample):
    B.integrand v w G Y n e z=B.actualKernel v w G n e z*Y z.2:=by
  rw [integrand,priced,actualKernel,smul_mul_assoc]

omit [Fintype I] in
theorem represent_native (J:E→Sample→ℂ) (n:ℕ) (e:ℝ):
    (fun x=>B.native v w G (J x) n e)=evaluate (B.actualKernel v w G n e) J:=by
  funext x
  simp only [native,evaluate,actual_times]

def RangeOrder (n:ℕ):Prop:=(B.Admitted G ∧ n≤2) ∨ B.SmoothRange G

theorem RangeOrder.lower {B:Chords} {G:Ground} {n k:ℕ} (p:B.RangeOrder G n) (d:k≤n):
    B.RangeOrder G k:=p.imp_left (fun a=>⟨a.1,d.trans a.2⟩)

theorem RangeOrder.admits {B:Chords} {G:Ground} {n:ℕ} (p:B.RangeOrder G n):B.Admitted G:=
  p.elim And.left SmoothRange.admits

theorem range_local {n:ℕ} (p:B.RangeOrder G n):B.LocalBound v w G n:=by
  rcases p with ⟨a,l⟩|s
  · exact B.bound_two v w G a n l
  exact B.bound_all v w G s n

theorem charge_native {n:ℕ} (p:B.RangeOrder G n) {Y:Sample→ℂ} (s:Insert Y) (e:ℝ):
    iteratedDeriv n (B.value v w G Y) e=B.native v w G Y n e:=by
  have b:=B.exchanges v w G s n (fun i l=>B.range_local v w G (p.lower l))
  rw [b.1]
  exact (b.2.2 e).2.2

theorem tested {n:ℕ} {e:ℝ} (p:B.RangeOrder G n ∨ (e=0 ∧ B.Admitted G)):
    Tested (B.actualKernel v w G n e):=by
  constructor
  · simpa only [funext (B.actual_times v w G (fun _=>1) n e),mul_one] using
      B.integrand_meas v w G (constant_insert 1) n e
  intro Y y
  rw [←funext (B.actual_times v w G Y n e)]
  rcases p with p|⟨rfl,a⟩
  · exact (B.actual v w G y (B.range_local v w G p) e).1
  exact (B.origin_absolute v w G y a n).1

end Chords
end UV.CriticalWilson
