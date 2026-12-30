import UV.AxialRelativeBasis
import UV.VisitCycleTraceRepair
import UV.AxialCuspScale

/-! A signed absolute spectral sum certifies a nuclear operator and the same trace in every complete complex basis. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

open UV.ExpandedRadialOperator UV.ThermalPair.Duhamel


section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι κ : Type*} {T : H →L[ℂ] H} {a : ι → ℝ}

theorem signed_cost (B : HilbertBasis ι ℂ H) (hd : ∀ i,T (B i)=(a i:ℂ) • B i)
    (ha : Summable a) :
    NuclearCost ι T (∑' i,|a i|) := by
  let v := fun i => T (B i)
  let R := fun i => (innerSL ℂ (B i)).smulRight (v i)
  have cost (i) : ‖B i‖ * ‖v i‖ = |a i| := by
    simp [v,hd,norm_smul,B.orthonormal.norm_eq_one]
  have mass := ha.abs.congr fun i => (cost i).symm
  have ops : Summable R := mass.of_norm_bounded fun i => by simp [R, ContinuousLinearMap.norm_smulRight_apply]
  refine ⟨B,v,mass,(tsum_congr cost).le,?_⟩
  suffices sum : (∑' i,R i)=T from sum ▸ ops.hasSum
  ext x
  have lhs := (ContinuousLinearMap.apply ℂ H x).hasSum ops.hasSum
  apply lhs.unique
  convert (B.hasSum_repr x).mapL T using 1
  funext i
  simp [v,R,B.repr_apply_apply]

theorem signed_trace (B : HilbertBasis ι ℂ H) (hd : ∀ i,T (B i)=(a i:ℂ) • B i)
    (ha : Summable a) (E : HilbertBasis κ ℂ H) :
    HasSum (fun i => ⟪E i,T (E i)⟫_ℂ) (↑(∑' i,a i):ℂ) := by
  have n := signed_cost B hd ha
  have h : diagonalTrace B T=(↑(∑' i,a i):ℂ) := by
    unfold diagonalTrace
    convert (Complex.hasSum_ofReal.mpr ha.hasSum).tsum_eq using 1
    apply tsum_congr
    intro i
    rw [hd,inner_smul_right,inner_self_eq_norm_sq_to_K,B.orthonormal.norm_eq_one]
    simp
  rw [←h,n.diagonalTrace_eq B E]
  exact (n.diagonal E).1.of_norm.hasSum

omit [CompleteSpace H] in
theorem norm_nuclear {C : ℝ} (h : NuclearCost ι T C) : ‖T‖≤C := by
  obtain ⟨u,v,hs,hk,ht⟩ := h
  rw [←ht.tsum_eq]
  have hs' : Summable (fun i => ‖(innerSL ℂ (u i)).smulRight (v i)‖) := by
    simpa [ContinuousLinearMap.norm_smulRight_apply] using hs
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  simpa [ContinuousLinearMap.norm_smulRight_apply] using hk

end

end UV.AxialGreen
