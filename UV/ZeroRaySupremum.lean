import UV.ZeroRayUniform

/-! Compact ray estimate with the actual two nested suprema. At zero,
the derivative is read from the positive-ray extension. -/

noncomputable section
open Set Real UV.RelativeSoft
namespace UV.MarkedRay

def jetSup (κ α m z R : ℝ) (r : Depth) :=
  ⨆ a : Fin 4, ⨆ t : Icc (0:ℝ) 4, |iteratedDeriv a.val (extension κ α m z R r) t|

theorem supremum_bound {κ α m : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (hm : 0 < m) (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ (E : Frame) (R : ℝ), 1 ≤ R → ∀ (r : Depth) (j : Fin 4),
      |responseTerm κ α m z E R j r| + ((2*π*R)^4)⁻¹ * |vacuumTerm κ α m z E R r| +
        jetSup κ α m z R r ≤ C * (1 + ((r:ℝ)⁻¹)^L) := by
  obtain ⟨C,hC,L,H⟩ := simultaneous_bound hκ hα hm z
  refine ⟨C,hC,L,fun E R hR r j => ?_⟩
  haveI : Nonempty (Icc (0:ℝ) 4) := ⟨⟨0,by constructor <;> norm_num⟩⟩
  rw [add_comm,← le_sub_iff_add_le]
  refine ciSup_le fun a => ciSup_le fun t => ?_
  rw [le_sub_iff_add_le,add_comm]
  exact H E R hR r j a.val (by omega) t t.property

end UV.MarkedRay