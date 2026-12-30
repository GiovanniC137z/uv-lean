import UV.CarrierBackgroundRange

/-! A constant grading commutes with the full carrier derivative. The
two-sided inverse acts on the entire Hilbert space at every positive mass. -/
noncomputable section
open Filter
open scoped ComplexInnerProductSpace Topology
namespace UV.CarrierBackground
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : Submodule ℂ H} {S : R →ₗ[ℂ] H}

variable {P : R →ₗ[ℂ] H}

def constantGrade (P : R →ₗ[ℂ] H) (F : Frame H) :=
  ∀ x : R, ∃ w : R, (w:H)=F.β x ∧ P w=F.β (P x)

theorem graded (F : Frame H) (hp : skew P) (hc : constantGrade P F) :
    skew (F.β.toLinearMap.comp P) := by
  intro y z
  constructor
  · intro h
    have hh (x : R) : ⟪P x,F.β y⟫ = -⟪(x:H),z⟫ := by rw [←F.hb]; exact h x
    obtain ⟨x,hx,hz⟩ := (hp _ _).mp hh
    obtain ⟨w,hw,he⟩ := hc x
    refine ⟨w,hw.trans (by rw [hx,F.square]),?_⟩
    change F.β (P w)=z
    rw [he,F.square,hz]
  · rintro ⟨w,rfl,rfl⟩ x
    obtain ⟨a,ha,he⟩ := hc w
    change ⟪F.β (P x),(w:H)⟫ = -⟪(x:H),F.β (P w)⟫
    rw [F.hb,←ha,←he,skew_inner hp x a]

theorem iso (F : Frame H) (x : H) : ‖F.β x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ),F.hb,F.square]

theorem inject (hs : skew S) {m : ℝ} (hm : 0<m) : Function.Injective (shift S m) := by
  intro x y h
  have he := lower hs hm (x-y)
  rw [map_sub,h,sub_self,norm_zero,zero_div] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem inverse [CompleteSpace H] {m : ℝ} (hm : 0<m) (F : Frame H) (q : ℝ)
    (hp : skew P) (hc : constantGrade P F) :
    ∃ G : H →L[ℂ] R, ‖G‖ ≤ 1/m ∧
      (∀ f,dirac P F q m (G f) = f) ∧ (∀ x,G (dirac P F q m x)=x) := by
  have hs := full_skew F q (graded F hp hc)
  let J := LinearEquiv.ofBijective (shift (part P F q) m) ⟨inject hs hm,onto hs hm⟩
  let M := J.symm.toLinearMap.comp F.β.toLinearMap
  have hi (f : H) : shift (part P F q) m (M f)=F.β f := J.apply_symm_apply _
  have hb (f : H) : ‖M f‖ ≤ 1/m * ‖f‖ := by
    apply (lower hs hm _).trans_eq
    rw [hi,iso]
    ring
  refine ⟨M.mkContinuous (1/m) hb,M.mkContinuous_norm_le (by positivity) hb,?_,?_⟩
  · intro f
    change dirac P F q m (M f)=f
    rw [←F.square (dirac P F q m (M f)),identity,hi,F.square]
  · intro x
    apply inject hs hm
    change shift (part P F q) m (M (dirac P F q m x))=_
    rw [hi,identity]

end UV.CarrierBackground
