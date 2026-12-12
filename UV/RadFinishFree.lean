import UV.RadFinishNormal

/-! Passage from a closed free form to its normal spectral coordinates.
The form norm includes the L² term, so the physical free levels have
the unit shift removed. The lift is for arbitrary finite-energy vectors. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace Topology ENNReal
namespace UV.RadFinish

variable {V H X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X}

namespace Form
variable (F : Form V H)

def freeEnergy (i : F.levels.ι) := (F.levels.invEnergy i)⁻¹-1

theorem free_expansion (hz : F.A = 0) (v : Wave F.levels.ι)
    (h : Summable fun n => (1+F.freeEnergy n)*‖v n‖^2) :
    ∃ u, F.J u = F.levels.basis.repr.symm v ∧
      ‖u‖^2 = ∑' n, (1+F.freeEnergy n)*‖v n‖^2 := by
  classical
  choose g hg he using fun i => F.eigen_lift (F.levels.eigen i).1 (F.levels.eigen i).2
  let f (i) := v i • g i
  have hh (s : Finset F.levels.ι) :
      ‖∑ i ∈ s, f i‖^2 = ∑ i ∈ s, (1+F.freeEnergy i)*‖v i‖^2 := by
    rw [← self_re,inner_sum,Complex.re_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [sum_inner, Finset.sum_eq_single_of_mem i hi]
    · have e := he i (g i)
      rw [hg,B,hz,add_zero,ContinuousLinearMap.one_apply] at e
      rw [self_re,show f i = v i • g i from rfl,norm_smul,mul_pow,← self_re (g i),e,
        Complex.re_ofReal_mul,self_re,F.levels.basis.orthonormal.norm_eq_one]
      unfold freeEnergy
      ring
    · intro j _ hji
      have e := he i (g j)
      rw [hg,B,hz,add_zero,ContinuousLinearMap.one_apply,
        orthonormal_iff_ite.mp F.levels.basis.orthonormal,if_neg hji,mul_zero] at e
      simp [f,inner_smul_left,inner_smul_right,e]
  have hs : Summable f := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (ε^2) (by positivity)
    refine ⟨s,fun t ht => ?_⟩
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    rw [hh]
    exact (le_abs_self _).trans_lt (hs t ht)
  refine ⟨∑' i, f i, ?_, ?_⟩
  · have h₁ := hs.hasSum.mapL F.J
    have h₂ := F.levels.basis.hasSum_repr (F.levels.basis.repr.symm v)
    simp only [LinearIsometryEquiv.apply_symm_apply] at h₂
    apply h₁.unique
    exact h₂.congr_fun fun i => by simp [f,hg]
  · apply tendsto_nhds_unique (hs.hasSum.norm.pow 2)
    exact (show Tendsto _ _ _ from h.hasSum).congr' (Eventually.of_forall fun s => (hh s).symm)

theorem free_proper (t : ℝ) : {i | F.freeEnergy i ≤ t}.Finite := by
  apply (ThermalPair.compact_eigenvalue_cutoff_finite F.R F.R_compact F.levels.basis
    F.levels.invEnergy (fun i => (F.levels.eigen i).2) (by positivity : 0 < (1+|t|)⁻¹)).subset
  intro i hi
  change (1+|t|)⁻¹ ≤ F.levels.invEnergy i
  rw [inv_le_comm₀ (by positivity) (F.levels.eigen i).1]
  change (F.levels.invEnergy i)⁻¹-1 ≤ t at hi
  linarith [le_abs_self t]

theorem free_nn (hz : F.A = 0) (h : ∀ x, ‖F.J x‖^2 ≤ ‖x‖^2) (i : F.levels.ι) :
    0 ≤ F.freeEnergy i := by
  obtain ⟨x,_,hn,he⟩ := F.energy_of_level i
  rw [energy,B,hz,add_zero,ContinuousLinearMap.one_apply,self_re] at he
  have hi := h x
  rw [hn,he,one_pow] at hi
  exact sub_nonneg.mpr hi

end Form

end UV.RadFinish
