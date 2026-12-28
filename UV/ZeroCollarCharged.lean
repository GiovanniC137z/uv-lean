import UV.ZeroCollarModes
import UV.ContinueCollarGreenSmoothing

/-! Tip regularity of every real shifted angular mode away from the neutral sector. No integral-momentum restriction enters the comparison. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ExpandedRadialOperator UV.ExpandedRadialTipBarrier

theorem charged_solution {c e : ℝ} (hc : 0<c) (he : 0<e) {f : RealRadialL2}
    (hf : greenOperator hc f=e • f) :
    Nonempty (Solution ((3*c)^2) e⁻¹ f) := by
  obtain ⟨u,g,h,hl,hr,hu,hg,h2⟩ := greenOperator_classical_mode hc he.ne' f hf
  obtain ⟨C,hC,hb⟩ := exists_bounded_inhomogeneous_second_derivative u g
    (fun r => e⁻¹*u r) hc h.continuousOn hl (continuousOn_const.mul h.continuousOn) hg
    (by intro r ha;rw [←sub_mul];exact h2 r ha)
  exact regularize h hl hr hu hg h2 hC (by intro r ha;rw [sub_mul];exact hb r ha)

theorem charged_tower {c : ℝ} (hc : 0<c) {ι : Type}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i,greenOperator hc (b i)=e i • b i) :
    ∃ B : Tower ((3*c)^2),∃ j : ι ≃ B.index,
      (∀ i,B.rate (j i)=(e i)⁻¹) ∧ ∀ i,B.basis (j i)=b i := by
  have hp (i : ι) := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  exact ⟨⟨ι,b,fun i => (e i)⁻¹,fun i => inv_pos.mpr (hp i),
    fun i => (charged_solution hc (hp i) (he i)).some⟩,Equiv.refl ι,fun _ => rfl,fun _ => rfl⟩

end UV.QuarticTrace