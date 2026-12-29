import UV.CriticalWilsonDegrees
import UV.CriticalWilsonExternalLimit

/-! All smooth source variations at arbitrary real amplitudes can be approximated by polynomial insertions, with a common bound at every finite moment. -/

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

def Resummed (D:ChordFrame) (J:Sample→ℂ):Prop:=
  Measurable J ∧ ∃ (P:Finset ℕ→Sample→ℂ) (U:Sample→ℝ),
    (∀ S,Lifted D (P S)) ∧ Moment U ∧ (∀ S X,‖P S X‖≤U X) ∧
    (∀ X,Tendsto (fun S=>P S X) atTop (𝓝 (J X)))

theorem resummed_const (D:ChordFrame) (c:ℂ):Resummed D (fun _=>c):=
  ⟨measurable_const,fun _ _=>c,fun _=>‖c‖,fun _=>lifted_const D c,Moment.const (norm_nonneg _),
    fun _ _=>le_rfl,fun _=>tendsto_const_nhds⟩

variable {D:ChordFrame} {J K:Sample→ℂ}

theorem Resummed.add (h:Resummed D J) (g:Resummed D K):Resummed D (fun X=>J X+K X):=by
  obtain ⟨m,P,U,f,u,a,b⟩:=h
  obtain ⟨n,Q,W,r,w,c,d⟩:=g
  exact ⟨m.add n,fun S X=>P S X+Q S X,_,fun S=>(f S).add (r S),u.add w,
    fun S X=>(norm_add_le ..).trans (add_le_add (a S X) (c S X)),fun X=>(b X).add (d X)⟩

theorem Resummed.mul (h:Resummed D J) (g:Resummed D K):Resummed D (fun X=>J X*K X):=by
  obtain ⟨m,P,U,f,u,a,b⟩:=h
  obtain ⟨n,Q,W,r,w,c,d⟩:=g
  refine ⟨m.mul n,fun S X=>P S X*Q S X,_,fun S=>(f S).mul (r S),u.mul w,
    fun S X=>?_,fun X=>(b X).mul (d X)⟩
  rw [norm_mul];exact mul_le_mul (a S X) (c S X) (norm_nonneg _) (u.nn X)


theorem Lifted.resummed (h:Lifted D J):Resummed D J:=by
  obtain ⟨m,P,U,f,u,a,b⟩:=h
  exact ⟨m,fun _=>J,U,fun _=>⟨m,P,U,f,u,a,b⟩,u,
    fun _ X=>le_of_tendsto ((b X).norm) (.of_forall fun S=>a S X),fun _=>tendsto_const_nhds⟩

theorem tilt_series {Z:Sample→ℝ} (p:ℂ) (h:Signal Z) (a:Lifted D (fun X=>(Z X:ℂ))):
    Resummed D (fun X=>Complex.exp (p*Z X)):=by
  refine ⟨Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp h.meas).const_mul p),fun S X=>pol (p*Z X) S,_,
    lifted_pol a p,h.cap ‖p‖,fun S X=>?_,fun X=>pol_limit _⟩
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using pol_cap (p*Z X) S

variable {I:Type} [Fintype I] {A:(Sample→ℝ)→Prop} {W:(I→ℝ)→Sample→ℂ}

theorem Variation.resummed (h:Variation A W)
    (g:∀ Z,A Z→Lifted D (fun X=>(Z X:ℂ))) (x:I→ℝ):Resummed D (W x):=by
  induction h with
  | scalar p _=>exact resummed_const D _
  | read Z _ z=>exact (g Z z).resummed
  | tilt p _ _ Z z h=>exact tilt_series _ z (g Z h)
  | add _ _ l r=>exact l.add r
  | mul _ _ l r=>exact l.mul r

open Modes in
theorem Modes.Input.resummed (P:Modes.Input D I) (l:List (I→ℝ)) (x:I→ℝ):
    Resummed D (varyMany l P.family.change x):=by
  let A (Z:Sample→ℝ):=Lifted D (fun X=>(Z X:ℂ))
  have d:P.family.carries A:=by
    intro i
    refine ⟨?_,(P.pr i).lifted⟩
    change Lifted D (fun X=>(linear (Modes.lift D (P.shift i)) X:ℂ))
    rw [(P.tr i).lift_current]
    exact (P.sr i).dual_ok.lifted
  exact ((P.family.variation d).many l).resummed (fun _ a=>a) x


end UV.CriticalWilson
