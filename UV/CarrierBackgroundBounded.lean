import UV.CarrierBackgroundGraph

/-! The measured background may vary in both carrier and position space.
No commutation between hopping and the carrier derivative is required. -/
noncomputable section
open Filter
open scoped ComplexInnerProductSpace Topology
namespace UV.CarrierBackground
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : Submodule ℂ H} {S : R →ₗ[ℂ] H}

theorem perturb (hs : skew S) (K : H →L[ℂ] H)
    (hk : ∀ u v, ⟪K u,v⟫ = -⟪u,K v⟫) :
    skew (S+K.toLinearMap.comp R.subtype) := by
  intro y z
  constructor
  · intro h
    have hh : ∀ x : R, ⟪S x,y⟫ = -⟪(x:H),z-K y⟫ := by
      intro x
      have he : ⟪S x+K x,y⟫ = -⟪(x:H),z⟫ := h x
      rw [inner_add_left,hk] at he
      rw [inner_sub_right]
      linear_combination he
    obtain ⟨w,rfl,hz⟩ := (hs _ _).mp hh
    refine ⟨w,rfl,?_⟩
    change S w + K w=z
    rw [hz,sub_add_cancel]
  · rintro ⟨w,rfl,rfl⟩ x
    change ⟪S x+K x,(w:H)⟫ = -⟪(x:H),S w+K w⟫
    rw [inner_add_left,inner_add_right,hk,skew_inner hs,neg_add]

structure Frame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  β : H →L[ℂ] H
  V : H →L[ℂ] H
  T : H →L[ℂ] H
  square : ∀ u, β (β u) = u
  hb : ∀ u v, ⟪β u,v⟫ = ⟪u,β v⟫
  hv : ∀ u v, ⟪V u,v⟫ = ⟪u,V v⟫
  ht : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫
  even : ∀ u, V (β u)=β (V u)
  odd : ∀ u, T (β u)= -(β (T u))

def B (F : Frame H) (q : ℝ) :=
  (Complex.I*q) • (F.β.comp F.V) + F.β.comp F.T

theorem b_skew (F : Frame H) (q : ℝ) (u v : H) :
    ⟪B F q u,v⟫ = -⟪u,B F q v⟫ := by
  simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,inner_add_right,inner_add_left,inner_smul_left,
    inner_smul_right,F.hb,F.ht,F.hv,F.odd,F.even,inner_neg_right]
  simp
  ring

def dirac (P : R →ₗ[ℂ] H) (F : Frame H) (q m : ℝ) (x : R) :=
  P x + (Complex.I*q) • F.V x + (m:ℂ) • F.β x + F.T x

def part (P : R →ₗ[ℂ] H) (F : Frame H) (q : ℝ) :=
  F.β.toLinearMap.comp P + (B F q).toLinearMap.comp R.subtype

theorem identity (P : R →ₗ[ℂ] H) (F : Frame H) (q m : ℝ) (x : R) :
    F.β (dirac P F q m x) = shift (part P F q) m x := by
  unfold dirac
  rw [map_add,map_add,map_add,map_smul,map_smul,F.square]
  change _ = (m:ℂ) • (x:H) + (F.β (P x) + ((Complex.I*q) • F.β (F.V x) + F.β (F.T x)))
  abel

theorem full_skew {P : R →ₗ[ℂ] H} (F : Frame H) (q : ℝ)
    (h : skew (F.β.toLinearMap.comp P)) : skew (part P F q) :=
  perturb h (B F q) (b_skew F q)

end UV.CarrierBackground
