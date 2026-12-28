import UV.ZeroCollarFamily
import UV.ExpandedNormalWordHeatAssembly

/-! The physical radial traces use the same neutral and charged Green bases as the periodic word calculation, now at all real shifts. Both resolvents have their smooth Dirichlet form cores. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ExpandedNormalWord UV.ExpandedNeutralRadial UV.ExpandedRadialOperator

def shiftedGreen (d : ℝ) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  if h : d=0 then neutralGreenOperator else
    greenOperator (by have := abs_pos.mpr h;positivity : 0 < |d| / 3)

abbrev Channel (d : ℝ) := RadialGreenBasis (shiftedGreen d)

theorem real_channels (d : ℝ) : Nonempty (Channel d) := by
  unfold Channel shiftedGreen
  split
  · obtain ⟨ι,b,e,_,he,_⟩ := neutralOperator_eigenbasis
    exact ⟨⟨ι,b,e,he⟩⟩
  next h =>
    have hc : 0 < |d| / 3 := div_pos (abs_pos.mpr h) (by norm_num)
    obtain ⟨ι,b,e,he⟩ := greenOperator_eigenbasis hc
    exact ⟨⟨ι,b,e,he⟩⟩

def shiftBasis (d : ℝ) : Channel d := (real_channels d).some

variable {d t : ℝ}

theorem channel_modes (B : Channel d) :
    ∃ A : Tower (d^2),∃ j : B.index ≃ A.index,
      (∀ i,A.rate (j i)=(B.eigenvalue i)⁻¹) ∧ ∀ i,A.basis (j i)=B.basis i := by
  have he (G : RealRadialL2 →L[ℝ] RealRadialL2) (heq : shiftedGreen d=G) (i : B.index) :
      G (B.basis i)=B.eigenvalue i • B.basis i :=
    (congrArg (fun A : RealRadialL2 →L[ℝ] RealRadialL2 => A (B.basis i)) heq.symm).trans
      (B.eigenvector i)
  by_cases h : d=0
  · rw [show d^2=(0:ℝ) by rw [h];norm_num]
    have he := he neutralGreenOperator (dif_pos h)
    exact neutral_tower B.basis B.eigenvalue
      (fun i => neutralGreen_eigenvalue_pos (B.basis.orthonormal.ne_zero i) (he i)) he
  have hc : 0 < |d| / 3 := div_pos (abs_pos.mpr h) (by norm_num)
  have he := he (greenOperator hc) (dif_neg h)
  have hk := charged_tower hc B.basis B.eigenvalue he
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ)≠0),sq_abs] at hk
  exact hk

theorem channel_rate_pos (B : Channel d) (i : B.index) : 0<(B.eigenvalue i)⁻¹ := by
  obtain ⟨A,j,hr,_⟩ := channel_modes B
  exact (A.positive (j i)).trans_eq (hr i)

def evolution (B : Channel d) (t : ℝ) :=
  spectralHeat B.basis (fun i => (B.eigenvalue i)⁻¹) (fun i => (channel_rate_pos B i).le) t

def heatEntry (B : Channel d) (t : ℝ) (i : B.index) :=
  ⟪B.basis i,evolution B t (B.basis i)⟫_ℝ

theorem heat_entry (B : Channel d) (ht : 0≤t) (i : B.index) :
    heatEntry B t i=exp (-t*(B.eigenvalue i)⁻¹) := by
  rw [heatEntry,evolution,spectralHeat_on_basis _ _ _ ht,real_inner_smul_right,
    real_inner_self_eq_norm_sq,B.basis.orthonormal.norm_eq_one]
  simp [neg_mul]

theorem channel_trace (S : Family) (B : Channel d) (ht : 0<t) :
    HasSum (heatEntry B t) (heat S t (d^2)) := by
  obtain ⟨A,j,hr,_⟩ := channel_modes B
  rw [fixed_heat S ht (sq_nonneg _) A]
  have he : heatEntry B t=A.kernel t ∘ j := by
    funext i
    rw [heat_entry B ht.le,Function.comp_apply,Tower.kernel,hr]
  rw [he]
  exact j.hasSum_iff.mpr (A.summable (sq_nonneg _) ht).hasSum

theorem dirichlet_cores :
    closure smoothNeutralFormGraph =
      (neutralFormDerivative.graph : Set (ComplexRadialL2 × ComplexRadialL2)) ∧
    ∀ (d : ℝ) (h : d≠0),
      let hc := div_pos (abs_pos.mpr h) (by norm_num : (0:ℝ)<3)
      closure (smoothRadialFormGraph hc) =
        ((radialFormDerivative hc).graph : Set (ComplexRadialL2 × ComplexRadialL2)) :=
  ⟨neutral_friedrichs_form_core,fun _ _ => radial_friedrichs_form_core _⟩

end UV.QuarticTrace