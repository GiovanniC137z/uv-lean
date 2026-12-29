import UV.CriticalWilsonTranslation

/-! Finite Fourier sources completed by pointwise convergence with a common all-moment envelope. The common external-mode net is kept separate from the charged and transverse internal sums. -/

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

def Lifted (D:ChordFrame) (J:Sample→ℂ):Prop:=
  Measurable J ∧ ∃ (P:Finset MeanZeroMode→Sample→ℂ) (U:Sample→ℝ),
    (∀ S,Fourier D (P S)) ∧ Moment U ∧ (∀ S X,‖P S X‖≤U X) ∧
    (∀ X,Tendsto (fun S=>P S X) atTop (𝓝 (J X)))

theorem lifted_const (D:ChordFrame) (c:ℂ):Lifted D (fun _=>c):=
  ⟨measurable_const,fun _ _=>c,fun _=>‖c‖,fun _=>fixed_one D c,Moment.const (norm_nonneg _),
    fun _ _=>le_rfl,fun _=>tendsto_const_nhds⟩

variable {D:ChordFrame} {J K:Sample→ℂ}

theorem Lifted.add (h:Lifted D J) (g:Lifted D K):Lifted D (fun X=>J X+K X):=by
  obtain ⟨m,P,U,f,u,a,b⟩:=h
  obtain ⟨n,Q,W,r,w,c,d⟩:=g
  exact ⟨m.add n,fun S X=>P S X+Q S X,_,fun S=>(f S).add (r S),u.add w,
    fun S X=>(norm_add_le ..).trans (add_le_add (a S X) (c S X)),fun X=>(b X).add (d X)⟩

theorem Lifted.mul (h:Lifted D J) (g:Lifted D K):Lifted D (fun X=>J X*K X):=by
  obtain ⟨m,P,U,f,u,a,b⟩:=h
  obtain ⟨n,Q,W,r,w,c,d⟩:=g
  refine ⟨m.mul n,fun S X=>P S X*Q S X,_,fun S=>(f S).mul (r S),u.mul w,
    fun S X=>?_,fun X=>(b X).mul (d X)⟩
  rw [norm_mul];exact mul_le_mul (a S X) (c S X) (norm_nonneg _) (u.nn X)

theorem Lifted.insert (h:Lifted D J):Insert J:=by
  obtain ⟨m,P,U,f,u,a,b⟩:=h
  exact ⟨m,(u.mono (fun X=>norm_nonneg _) m.norm
    (fun X=>le_of_tendsto ((b X).norm) (.of_forall fun S=>a S X))).all 2⟩

variable {I:Type} [Fintype I] {A:(Sample→ℝ)→Prop} {W:(I→ℝ)→Sample→ℂ}

theorem Variation.lifted (h:Variation A W)
    (g:∀ Z,A Z→Lifted D (fun X=>(Z X:ℂ))):Lifted D (W 0):=by
  induction h with
  | scalar p _=>exact lifted_const D _
  | read Z _ z=>exact g Z z
  | tilt p _ z _ _ _=>simp only [z,zero_mul,Complex.exp_zero];exact lifted_const D 1
  | add _ _ l r=>exact l.add r
  | mul _ _ l r=>exact l.mul r


end UV.CriticalWilson
