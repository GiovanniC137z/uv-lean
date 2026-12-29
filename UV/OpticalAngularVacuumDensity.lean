import UV.OpticalAngularVacuumDiagonal
import UV.ExpandedHilbertSchmidtPreparation

/-! A nonzero positive density with finite diagonal trace supplies its own Hilbert–Schmidt preparation. The square root is constructed by continuous functional calculus. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
open ContinuousLinearMap

def Represents (v:ℕ→H) (ρ:H→L[ℂ]H):Prop:=
    ∀ z:H,HasSum (fun i=>‖⟪v i,z⟫‖^2) ⟪ρ z,z⟫.re

def Density (b:HilbertBasis ℕ ℂ H) (ρ:H→L[ℂ]H):Prop:=
    ρ.IsPositive ∧ ρ≠0 ∧ Summable (fun i=>⟪ρ (b i),b i⟫.re)

omit [CompleteSpace H] in
theorem parseval {J:Type} (b:HilbertBasis J ℂ H) (v:H):
    HasSum (fun j=>‖⟪b j,v⟫‖^2) (‖v‖^2):=by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,b.repr_apply_apply,LinearIsometryEquiv.norm_map]
    using lp.hasSum_norm (by norm_num: (0:ℝ)<(2:ℝ≥0∞).toReal) (b.repr v)

theorem represents_root (b:HilbertBasis ℕ ℂ H) {S ρ:H→L[ℂ]H} (h:S.comp S.adjoint=ρ):
    Represents (fun i=>S (b i)) ρ:=by
  intro z
  have a:=parseval b (S.adjoint z)
  simp only [ContinuousLinearMap.adjoint_inner_right] at a
  have t:=apply_norm_sq_eq_inner_adjoint_left S.adjoint z
  rw [adjoint_adjoint,h] at t
  rw [t] at a
  exact a

theorem density_root (b:HilbertBasis ℕ ℂ H) {ρ:H→L[ℂ]H} (u:Density b ρ):
    ∃ S:H→L[ℂ]H,S≠0 ∧ S.comp S.adjoint=ρ ∧ Summable (fun i=>‖S (b i)‖^2) ∧
      Represents (fun i=>S (b i)) ρ ∧ (∀ i,‖S (b i)‖^2=⟪ρ (b i),b i⟫.re):=by
  let S:=CFC.sqrt ρ
  obtain ⟨f,g,_⟩:=ExpandedHilbertSchmidt.positive_square_root ρ u.1
  have r:S.comp S.adjoint=ρ:=g
  have l:S.adjoint.comp S=ρ:=by rw [show S.adjoint=S from f,←r];rw [show S.adjoint=S from f]
  have t (i:ℕ):‖S (b i)‖^2=⟪ρ (b i),b i⟫.re:=by
    rw [apply_norm_sq_eq_inner_adjoint_left,l]
    rfl
  refine ⟨S,?_,r,u.2.2.congr (fun i=>(t i).symm),represents_root b r,t⟩
  intro k
  apply u.2.1
  rw [←r,k]
  simp

end UV.WilsonForm.AngularVacuum
