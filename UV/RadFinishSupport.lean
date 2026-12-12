import UV.RadFinishSpectrum

/-! The neutral vacuum is an actual eigenvector in the all-unblocked
summand. State inequalities persist at every accumulation point of the
joint energy and momentum labels in the spectral chart. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal
namespace UV.RadFinish
open SectorPlane

theorem Form.level_of_ground {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Form V H) (u : V) (E : ℝ) (h : ‖F.J u‖ = 1)
    (he : ∀ z, ⟪z,F.B u⟫ = (E:ℂ)*⟪F.J z,F.J u⟫) :
    ∃ i : F.levels.ι, (F.levels.invEnergy i)⁻¹ = E := by
  have hex : ∃ i, ⟪F.levels.basis i,F.J u⟫ ≠ 0 := by
    by_contra! hz
    have hzero : F.levels.basis.repr (F.J u) = 0 := by
      ext i
      rw [HilbertBasis.repr_apply_apply,hz]
      rfl
    have hn := congrArg norm hzero
    rw [LinearIsometryEquiv.norm_map,h,norm_zero] at hn
    exact one_ne_zero hn
  obtain ⟨i,hi⟩ := hex
  obtain ⟨x,hx,hp⟩ := F.eigen_lift (F.levels.eigen i).1 (F.levels.eigen i).2
  have hm := he x
  rw [← F.symmetric,← inner_conj_symm,hp, hx,map_mul,Complex.conj_ofReal,inner_conj_symm] at hm
  exact ⟨i,Complex.ofReal_injective (mul_right_cancel₀ hi hm)⟩

variable {X N I : Type} [MeasurableSpace X] {μ : Measure X} {R : Normal N μ}
  {S : Slots I} {m : ℝ} {P : Hop S R} [DecidableEq I] {T : Shift P}

namespace Shift.Ground
variable (G : T.Ground m)

theorem vacuum_eigen (z : (Block.empty (I:=I)).rows N) :
    ⟪z,(T.block m Block.empty).B G.vac⟫ =
      (G.E:ℂ)*⟪(T.block m Block.empty).J z,(T.block m Block.empty).J G.vac⟫ := by
  refine ((T.base m).compressed_pair (Block.empty.rows N) z G.vac).trans ?_
  exact G.eigen z

theorem vacuum_atom : ∃ z : T.Levels m, z.1.charge = 0 ∧ z.1.momentum S = 0 ∧ G.gap z = 0 := by
  obtain ⟨i,hi⟩ := (T.block m Block.empty).level_of_ground G.vac G.E
    G.vacuum.2.2.1 G.vacuum_eigen
  refine ⟨⟨Block.empty,i⟩,G.vacuum.1,G.vacuum.2.1,?_⟩
  change ((T.block m Block.empty).levels.invEnergy i)⁻¹ +
    (Block.empty.energy S m - T.L) - (G.E-T.L) = 0
  rw [hi]
  simp [Block.energy,Block.empty,sub_eq_add_neg]

def neutralSpectrum (p : Spatial) := closure {E | ∃ z : T.Levels m,
  z.1.charge = 0 ∧ z.1.momentum S = p ∧ G.gap z = E}

theorem closed_fiber (hm : 0 < m) {p : Spatial} (hp : p ≠ 0) :
    G.neutralSpectrum p ⊆ Ici (√(‖p‖^2+4*m^2)) := by
  refine closure_minimal ?_ isClosed_Ici
  rintro E ⟨z,hc,rfl,rfl⟩
  exact G.lower_pair hm z hc hp

def photonSpectrum := closure {q : Spatial × ℝ | ∃ (z : T.Levels m) (n : ℕ)
    (k : Fin n → Spatial), z.1.charge = 0 ∧
    z.1.momentum S + ∑ j, k j = q.1 ∧ G.gap z + ∑ j, ‖k j‖ = q.2}

theorem closed_cone : G.photonSpectrum ⊆ {q : Spatial × ℝ | ‖q.1‖ ≤ q.2} := by
  refine closure_minimal ?_ (isClosed_le continuous_fst.norm continuous_snd)
  rintro q ⟨z,n,k,_,hp,he⟩
  change ‖q.1‖ ≤ q.2
  rw [←hp,←he]
  exact G.forward z k

end Shift.Ground
end UV.RadFinish
