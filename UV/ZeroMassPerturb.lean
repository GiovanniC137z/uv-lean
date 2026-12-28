import UV.ZeroMassCoupling

/-! The interacting graph is again self-adjoint with the original gap. Its resolvent formula is an identity of operators on the full internal space. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap t g : ℝ} (D : Massive E gap) (χ : E) (hg : 0≤g) (ht : 0≤t)

def Massive.coupled : Massive E gap where
  pos := D.pos
  graph x y := D.graph x (y-charge χ g x)
  single := fun h k => sub_left_inj.mp (D.single h k)
  add := by
    intro x y u v h k
    have he : charge χ g (x+u) = charge χ g x + charge χ g u := by
      rw [charge,inner_add_right,mul_add,add_smul]; rfl
    rw [he,add_sub_add_comm]
    exact D.add h k
  mul := by
    intro a x y h
    have he : charge χ g (a • x) = a • charge χ g x := by
      rw [charge,charge,inner_smul_right,mul_left_comm,smul_smul]
    rw [he,←smul_sub]
    exact D.mul a h
  symm := by
    intro x y u v h k
    have he := D.symm h k
    rw [inner_sub_left,inner_sub_right,charge_symm] at he
    exact sub_left_inj.mp he
  lower := by
    intro x y h
    have he := D.lower h
    rw [inner_sub_left,Complex.sub_re] at he
    exact he.trans (sub_le_self _ (charge_pos χ hg x))
  onto := fun _ ht f => ⟨D.reduced χ g ht f,D.reduced_eq χ hg ht f⟩

theorem Massive.rank_inverse (f : E) :
    (D.coupled χ hg).R ht f =
      D.R ht f - ((D.discount χ g ht:ℂ)*⟪D.R ht χ,f⟫_ℂ) • D.R ht χ :=
  (D.coupled χ hg).unique ht ((D.coupled χ hg).inverse ht f) (D.reduced_eq χ hg ht f)

theorem Massive.rank_change (f : E) :
    D.R ht f - (D.coupled χ hg).R ht f =
      ((D.discount χ g ht:ℂ)*⟪D.R ht χ,f⟫_ℂ) • D.R ht χ := by
  rw [D.rank_inverse χ hg ht,sub_sub_cancel]

theorem Massive.rank_norm (hχ : ‖χ‖ = 1) (f : E) :
    ‖D.R ht f - (D.coupled χ hg).R ht f‖ ≤ g*(gap+t)⁻¹^2*‖f‖ := by
  have h := D.norm_bound ht (D.inverse ht χ)
  rw [hχ,mul_one] at h
  rw [D.rank_change χ hg ht,norm_smul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (D.discount_bounds χ hg ht).1]
  calc
    _ ≤ g*((gap+t)⁻¹*‖f‖)*(gap+t)⁻¹ := by
      have hu := D.pos
      have hd := (D.discount_bounds χ hg ht).1
      gcongr
      · exact (D.discount_bounds χ hg ht).2
      · exact (norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    _ = _ := by ring

end UV.MassShell