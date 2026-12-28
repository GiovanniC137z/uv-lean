import UV.ZeroRotationJoint

/-! In particular one may follow the first reciprocal point on any of the four axes, in a sector frame adapted to that unit direction. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.EuclideanLattice

variable {d : ℕ → ℝ} (hp : ∀ n,0 < d n) (hu : ∀ n,d n ≤ 1)
  (hf : Tendsto d atTop (𝓝 0)) (i : Fin 4)

include hp hu hf

theorem first_axis :
    Approach (osAxis i) (fun n => d n • (osAxis i).val) ∧
      Mesh (fun n => d n • (osAxis i).val) d := by
  have he (n) : ‖d n • (osAxis i).val‖ = d n := by
    rw [norm_smul,(osAxis i).property,mul_one,Real.norm_of_nonneg (hp n).le]
  refine ⟨⟨?_,fun n => norm_pos_iff.mp (by rw [he]; exact hp n),?_⟩,
    ⟨hp,hu,hf,?_⟩⟩
  · simpa using hf.smul_const (osAxis i).val
  · simp_rw [he]
    exact tendsto_const_nhds.congr fun n => (inv_smul_smul₀ (hp n).ne' (osAxis i).val).symm
  · intro n
    refine ⟨fun j => if j=i then 1 else 0,?_⟩
    ext j
    simp [osAxis,gridPoint,EuclideanSpace.single_apply]

theorem first_block {m a : ℝ} (hm : 0<m) (ha : 0<a) (e : ℝ)
    {ι : Type*} [Fintype ι] (P : ι → ProperGraph) :
    ∃ c : ℂ, ∀ l r : Fin 4,l≠0 → r≠0 →
      Tendsto (fun n => ∑ z,physical (P z) a m e (toward (osAxis i)) l r
        (d n • (osAxis i).val)) atTop (𝓝 (if l=r then c else 0)) ∧
      Tendsto (fun n => ∑ z,electric (P z) a m e (d n) (toward (osAxis i)) l r
        (d n • (osAxis i).val)) atTop (𝓝 (if l=r then c else 0)) := by
  obtain ⟨c,H⟩ := torus_soft hm ha e P
  obtain ⟨hk,hd⟩ := first_axis hp hu hf i
  refine ⟨c,?_⟩
  intro l r hl hr
  have h := H _ _ (toward_unit (osAxis i)) _ hk l r hl hr
  have hj := transverse_projection (toward (osAxis i)) l r hr
  rw [toward_unit] at hj
  have ht := And.intro h.1 (h.2 d hd)
  rw [hj] at ht
  by_cases hx : l=r <;> simpa [hx] using ht

end UV.HeatRotation