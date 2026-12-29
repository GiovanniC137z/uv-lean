import UV.PauliFierzInverse

/-! Adjoint construction for the injection of a complete form domain into the physical Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open ContinuousLinearMap UV.PauliFierz.Spectral
variable {D V:Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (J:D→L[ℂ] V)

theorem dense_inverse (m:Function.Injective J) (d:DenseRange J):DenseRange (PauliFierz.Spectral.inverse J):=by
  suffices h:DenseRange (adjoint J) from d.comp h J.continuous
  change Dense ((LinearMap.range (adjoint J).toLinearMap : Submodule ℂ D) : Set D)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y h
  apply m
  rw [map_zero]
  apply ext_inner_left ℂ
  intro x
  rw [inner_zero_right,←adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ y).mp h _ ⟨x,rfl⟩

theorem inverse_variation (u w:V): PauliFierz.Spectral.inverse J (w+u)=u ↔
    ∃ y:D,J y=u ∧ ∀ v:D,⟪v,y⟫=⟪J v,w+u⟫:=by
  constructor
  · exact fun h=>⟨adjoint J (w+u),h,fun v=>adjoint_inner_right ..⟩
  rintro ⟨y,rfl,h⟩
  have p:adjoint J (w+J y)=y:=by
    apply ext_inner_left ℂ
    intro v;rw [adjoint_inner_right,h]
  exact congrArg J p


theorem resolvent_exists (m:Function.Injective J) (d:DenseRange J):
    ∃ R:V→L[ℂ] V,R.IsPositive ∧ DenseRange R ∧
      ∀ u w:V,R (w+u)=u ↔ ∃ y:D,J y=u ∧ ∀ v:D,⟪v,y⟫=⟪J v,w+u⟫:=
  ⟨_,inverse_pos J,dense_inverse J m d,inverse_variation J⟩


omit [CompleteSpace D] in
theorem subspace_inverse (K:Submodule ℂ D) [CompleteSpace K] (T:K→L[ℂ] V)
    (m:Function.Injective T) (d:DenseRange T):
    ∃ R:V→L[ℂ] V,R.IsPositive ∧ DenseRange R ∧
      ∀ u w:V,R (w+u)=u ↔ ∃ y:K,T y=u ∧ ∀ v:K,⟪v,y⟫=⟪T v,w+u⟫:=
  resolvent_exists (D:=↥K) (V:=V) T m d

theorem unshift_adjoint {A:V→L[ℂ] V} (a:IsSelfAdjoint A) (z w:V):
    (∀ u y,A (y+u)=u→⟪z,y⟫=⟪w,u⟫)↔A (w+z)=z:=by
  rw [←PauliFierz.Spectral.self_adjoint a]
  constructor
  · intro h u y r
    have b:=h u (y-u) (by rw [sub_add_cancel];exact r)
    rw [inner_sub_right] at b
    rw [inner_add_left]; exact sub_eq_iff_eq_add.mp b
  intro h u y r
  have b:=h u (y+u) r
  rw [inner_add_right,inner_add_left] at b
  exact add_right_cancel b


end UV.Conversion
