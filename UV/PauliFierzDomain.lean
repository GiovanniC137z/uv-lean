import UV.PauliFierzPair

/-! The common invariant domain as an honest subspace of L². All descended operators act on equivalence classes. Bosonic Fock space is its Hilbert closure. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def particles : Submodule ℂ Ambient where
  carrier:={z|∃ f,Test f ∧ vec f=z}
  zero_mem':=⟨0,test_zero,vec_zero⟩
  add_mem':=by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,l,rfl⟩
    exact ⟨_,h.add l,h.plus l⟩
  smul_mem':=by
    rintro c _ ⟨f,h,rfl⟩
    exact ⟨_,h.smul c,h.scale c⟩

abbrev D := ↥particles
abbrev Fock := ↥particles.topologicalClosure
def embed : D →ₗ[ℂ] Fock := Submodule.inclusion particles.le_topologicalClosure

theorem embed_ip (x y:D):⟪embed x,embed y⟫=⟪x,y⟫:=rfl
theorem embed_norm (x:D):‖embed x‖=‖x‖:=rfl

theorem embed_dense : DenseRange embed := by
  intro x
  rw [closure_subtype]
  exact show (x:Fock).val ∈ closure _ from by
    rw [show Subtype.val '' range embed=(particles:Set Ambient) from by
      ext y
      constructor
      · rintro ⟨_,⟨z,rfl⟩,rfl⟩
        exact z.property
      · intro h
        exact ⟨_,⟨(⟨y,h⟩:D),rfl⟩,rfl⟩]
    exact x.property

variable {f g:Wave}

def Test.ket (h:Test f):D:=⟨vec f,f,h,rfl⟩

theorem Test.ket_add (h:Test f) (l:Test g) : (h.add l).ket=h.ket+l.ket :=
  Subtype.ext (h.plus l)

theorem Test.ket_scale (h:Test f) (z:ℂ) : (h.smul z).ket=z • h.ket :=
  Subtype.ext (h.scale z)

theorem Test.ket_real (h:Test f) (z:ℝ) : (h.smul (z:ℂ)).ket=z • h.ket := by
  rw [h.ket_scale,Complex.coe_smul]

theorem Test.ket_sub (h:Test f) (l:Test g) : (h.sub l).ket=h.ket-l.ket :=
  Subtype.ext (h.minus l)

theorem test_ket_zero : test_zero.ket=0 := Subtype.ext vec_zero

theorem ket_surj (x:D) : ∃ (f:Wave) (h:Test f),h.ket=x := by
  obtain ⟨f,h,a⟩:=x.property
  exact ⟨f,h,Subtype.ext a⟩

theorem ket_ext {x y:D} (a:∀ f (h:Test f),⟪x,h.ket⟫=⟪y,h.ket⟫) : x=y := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨_,h,rfl⟩:=ket_surj z
  exact a _ h

end UV.PauliFierz
