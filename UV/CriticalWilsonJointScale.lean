import UV.CriticalWilsonJointCircle
import UV.CriticalWilsonJointKernel
import UV.CriticalWilsonMarks
import UV.ZeroProbeRate

/-! Uniform control of the charge derivatives for the spin basis, including the fixed open probes. Parseval identifies the Hilbert–Schmidt cost in the two complete bases. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge UV.BoundedHop UV.CellSpectrum UV.RelativeSoft
open UV.ChargeGrowth Matrix
open scoped Matrix.Norms.Frobenius
variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (F : UV.BoundedHop.Field) (m : ℝ)

theorem basis_invariance {X I J : Type} [MeasurableSpace X] [Countable I] [Countable J]
    (ρ : Measure X) [IsFiniteMeasure ρ] (K : SlabKernel.Bounded X)
    (b : HilbertBasis I ℂ (Lp ℂ 2 ρ)) (c : HilbertBasis J ℂ (Lp ℂ 2 ρ)) :
    ‖table ρ b K‖ = ‖table ρ c K‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  rw [table_sq,table_sq,columns_cost,columns_cost]

theorem basis_value (k : ℕ) (e : ℝ) :
    ‖jetTable D.basis hs F (spinBasis D 4) m k e‖ = ‖hop D hs F m k e‖ := by
  simp only [hop,jetTable,Prod.norm_def,norm_smul]
  rw [basis_invariance (spinVolume D.basis) _ (spinBasis D 4) (blockBasis D)]

theorem spin_budget :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {σ : ℝ} (hs : 0 < σ), σ ≤ 1 →
      ∀ F : UV.BoundedHop.Field, ∀ k,
        ‖jetTable D.basis hs F (spinBasis D 4) m k 0‖ ≤ C k / σ^3 * F.M^k := by
  obtain ⟨C,hc,ht⟩ := price_all D m
  refine ⟨C,hc,fun {σ} hσ h F k => ?_⟩
  rw [basis_value]
  refine (ht hσ h F F.hm F.hb k 0).2.trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (hc k)
  apply pow_le_pow_left₀ (mul_nonneg hσ.le F.hm)
  exact mul_le_of_le_one_left F.hm h

variable {l : ℕ} (v w : Fin l → Fiber D 4)

theorem bordered_budget :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {σ : ℝ} (hs : 0 < σ), σ ≤ 1 →
      ∀ F : UV.BoundedHop.Field, 1 ≤ F.M → ∀ k,
        ‖iteratedDeriv k (jointTable D hs F v w m) 0‖ ≤ C k / σ^3 * F.M^k := by
  obtain ⟨C,hc,ht⟩ := spin_budget D m
  let U := constantBorder D v w m
  let L := extendTable WholeIndex (Fin l)
  refine ⟨fun k => ‖U‖ + ‖L‖ * C k,fun k => add_nonneg (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (hc k)),fun {σ} hσ h F hF k => ?_⟩
  let g := jetTable D.basis hσ F (spinBasis D 4) m 0
  have hh : jointTable D hσ F v w m = fun x => U + L (g x) :=
    funext (joint_affine D hσ id v w m F)
  rw [hh]
  have a := table_smooth D.basis hσ F (spinBasis D 4) m
  refine (affine_estimate a.1 L U 0 (D:=fun j => C j/σ^3) hF
    (fun j => by rw [a.2];exact ht hσ h F j) k).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg F.hm _)
  rw [add_div,mul_div_assoc]
  exact add_le_add (le_div_self (norm_nonneg _) (by positivity)
    (pow_le_one₀ hσ.le h)) le_rfl

end UV.CriticalWilson.Simultaneous
