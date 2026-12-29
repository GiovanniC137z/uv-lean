import UV.MagneticConversionSum
import UV.MagneticConversionInverse

/-! Variational identification, including the shift by exactly one, the full adjoint graph and positivity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {F:Free μ}
namespace Interaction
variable (B:Interaction F Y)
local notation "W" => WithLp 2 (X × WithLp 2 (X × Y))
open ContinuousLinearMap UV.PauliFierz.Spectral


theorem exists_inverse : ∃ A:X→L[ℂ] X,A.IsPositive ∧ DenseRange A ∧
      ∀ u w:X,A (w+u)=u ↔ ∃ y:B.Space,B.incl y=u ∧ ∀ v:B.Space,⟪v,y⟫=⟪B.incl v,w+u⟫:=by
  have a:=subspace_inverse (D:=W) (V:=X) B.form B.incl B.inject B.dense
  exact a

def R:X→L[ℂ] X:=B.exists_inverse.choose
theorem pos:B.R.IsPositive:=B.exists_inverse.choose_spec.1
theorem symm:IsSelfAdjoint B.R:=B.pos.isSelfAdjoint

def H (u w:X) :Prop:=B.R (w+u)=u

theorem variational (u w:X): B.H u w ↔
    ∃ y:B.Space,B.incl y=u ∧ ∀ v:B.Space,⟪v,y⟫=⟪B.incl v,w+u⟫:=
  B.exists_inverse.choose_spec.2.2 u w

theorem R_dense:DenseRange B.R:=B.exists_inverse.choose_spec.2.1
theorem R_inj:Function.Injective B.R:=PauliFierz.Spectral.injective B.symm B.R_dense

theorem recover (v:X):B.H (B.R v) (v-B.R v):=by rw [H,sub_add_cancel]

theorem graph_adjoint (z w:X):
    (∀ u y,B.H u y→⟪z,y⟫=⟪w,u⟫)↔B.H z w:=unshift_adjoint B.symm z w

theorem exact_value {u w:X} (h:B.H u w):∃ z y,F.Root u z ∧ (u,y)∈B.graph ∧
    ⟪u,w⟫.re=‖z‖^2+‖y‖^2:=by
  obtain ⟨v,rfl,b⟩:=(B.variational u w).mp h
  refine ⟨_,_,B.root v,B.graph_mem v,?_⟩
  have e:=congrArg Complex.re (b v)
  have e1:⟪v,v⟫.re=‖v‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  have e2:⟪B.incl v,B.incl v⟫.re=‖B.incl v‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) (B.incl v)).symm
  rw [inner_add_right,Complex.add_re,e1,e2] at e
  change ‖v.val‖^2=_ at e
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 (v.val.snd),incl_eq] at e
  rw [incl_eq];linarith

def SelfAdjoint :Prop:=
  Dense {u|∃ w,B.H u w} ∧ (∀ u w z,B.H u w→B.H u z→w=z) ∧
  (∀ z w,(∀ u y,B.H u y→⟪z,y⟫=⟪w,u⟫)↔B.H z w) ∧
  ∀ z w,B.H z w→0≤⟪z,w⟫.re

theorem hamiltonian : B.SelfAdjoint:=by
  refine ⟨?_,?_,B.graph_adjoint,?_⟩
  · refine (show Dense (Set.range B.R) from B.R_dense).mono ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨_,B.recover v⟩
  · intro z w w' h k
    exact add_right_cancel (B.R_inj (show B.R (w+z)=B.R (w'+z) from Eq.trans h (Eq.symm k)))
  intro z w h
  obtain ⟨_,_,_,_,e⟩:=B.exact_value h
  rw [e];positivity


end Interaction
end UV.Conversion
