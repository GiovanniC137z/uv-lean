import UV.CTRootedDepthModel

/-! Uniform power costs of each actual contact in the finite electric
jet, including interpolation along the normalized determinant. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

theorem ct_contact_budget {B : Type*} {F : B → CTField Q (CTDepth → Mat)} {f}
    (hf : CTCombination F f)
    (h : ∀ i, CTBudget (fun r (p : Q × RootMomentum) => ‖F i p.1 p.2 r‖)) :
    CTBudget (fun r (p : Q × RootMomentum) => ‖f p.1 p.2 r‖) := by
  induction hf with
  | zero => simp only [Pi.zero_apply,norm_zero]; exact .const _
  | atom i => exact h i
  | add _ _ ha hb =>
    exact (ha.add hb).mono (fun _ _ => norm_add_le _ _)
  | scale u _ M hm _ ih =>
    apply ((CTBudget.const M).mul ih (fun _ _ => norm_nonneg _)).mono
    intro r p
    simp only [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)

theorem CTDepthModel.root_budget (D : CTDepthModel ι) (w : RootWilsonRoute Q) :
    CTBudget (fun r (p : Q × RootMomentum) => ‖D.root w p.1 p.2 r‖) := by
  obtain ⟨C,h,b⟩ := D.bounds w.order
  exact ⟨fun r => C*r.val⁻¹^6,⟨C,6,h,fun _ => le_rfl⟩,
    fun r p => (b r w.direction (w.base p.1) (fun i => w.photon i p.1)).1 p.2.2⟩

theorem CTDepthModel.vertex_budget (D : CTDepthModel ι) (w : Option (RootWilsonRoute Q)) :
    CTBudget (fun r (p : Q × RootMomentum) => ‖D.vertex w p.1 p.2 r‖) := by
  cases w with
  | none => exact CTBudget.const ‖(1:Mat)‖
  | some w => exact D.root_budget w

theorem CTRootedSource.operator_budget (U : CTRootedSource Q P K) (D : CTDepthModel ι)
    (hU : U.straight) (v : P) (vs : List P) (i j : K) :
    CTBudget (fun r (p : Q × RootMomentum × Set.Icc (0:ℝ) 1) =>
      ‖ctJet (v::vs) ((U.action (D.M r).rooted).operator (D.M r).mass
        (fun _ => p.2.2.val) i j p.1 p.2.1) 0‖) := by
  have ha := ct_contact_budget (U.temporal_depth D (v::vs) i j) D.vertex_budget
  have hb := ct_contact_budget (U.spatial_depth D hU (v::vs) i j) D.root_budget
  apply ((ha.add hb).comp (fun _ (p : Q × RootMomentum × Set.Icc (0:ℝ) 1) => (p.1,p.2.1))).mono
  intro r p
  rw [CTAction.operator_jet]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.2.2.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) p.2.2.property.2

end UV.SectorPlane
