import UV.CriticalWilsonJoint
import UV.CriticalWilsonKernelTest

/-! Repeated and mixed source directions commute with every available charge derivative. Joint continuity is obtained on the whole real parameter space. Normalization always divides by the same unvaried vacuum. -/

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

include h

theorem mixed_native {n:ℕ} {e:ℝ} (p:B.RangeOrder G n ∨ (e=0 ∧ B.Admitted G)) (l:List E):
    mixed l (fun x=>B.native v w G (J x) n e)=
      fun x=>B.native v w G (varyMany l J x) n e:=by
  rw [B.represent_native v w G J n e,B.represent_native v w G (varyMany l J) n e]
  exact mixed_eval (B.tested v w G p) h l

theorem native_smooth {n:ℕ} {e:ℝ} (p:B.RangeOrder G n ∨ (e=0 ∧ B.Admitted G)):
    ContDiff ℝ ∞ (fun x=>B.native v w G (J x) n e):=by
  rw [B.represent_native v w G J n e]
  exact (B.tested v w G p).evaluate_smooth h

theorem mixed_charge {n:ℕ} (p:B.RangeOrder G n) (l:List E):
    (∀ e,mixed l (fun x=>iteratedDeriv n (B.value v w G (J x)) e)=
      fun x=>B.native v w G (varyMany l J x) n e) ∧
    Continuous (fun z:E×ℝ=>mixed l (fun x=>iteratedDeriv n (B.value v w G (J x)) z.2) z.1):=by
  have k (e):mixed l (fun x=>iteratedDeriv n (B.value v w G (J x)) e)=
      fun x=>B.native v w G (varyMany l J x) n e:=by
    simp_rw [fun x=>B.charge_native v w G p (h.insert x) e]
    exact B.mixed_native v w G h (Or.inl p) l
  refine ⟨k,?_⟩
  simp_rw [k]
  exact B.joint_order v w G (h.many l) (B.range_local v w G p)

variable (a:B.Admitted G)
include a

theorem mixed_value (l:List E) (x:E):
    (fun e=>mixed l (fun y=>B.value v w G (J y) e) x)=
      B.value v w G (varyMany l J x):=by
  have p:B.RangeOrder G 0:=Or.inl ⟨a,by decide⟩
  funext e
  simpa only [iteratedDeriv_zero,B.charge_native v w G p ((h.many l).insert x) e |>.symm] using
    congrFun ((B.mixed_charge v w G h p l).1 e) x

theorem source_smooth (e:ℝ):ContDiff ℝ ∞ (fun x=>B.value v w G (J x) e):=by
  have p:B.RangeOrder G 0:=Or.inl ⟨a,by decide⟩
  have d:=B.native_smooth v w G h (e:=e) (Or.inl p)
  simpa only [fun x=>(B.charge_native v w G p (h.insert x) e).symm,iteratedDeriv_zero] using d

theorem mixed_normalized (l:List E) (x:E):
    (fun e=>mixed l (fun y=>B.normalized v w G (J y) e) x)=
      B.normalized v w G (varyMany l J x):=by
  funext e
  simp only [normalized,div_eq_mul_inv]
  rw [mixed_const _ _ (B.source_smooth v w G h a e),←B.mixed_value v w G h a l x]

end Chords
end UV.CriticalWilson
