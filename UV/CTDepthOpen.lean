import UV.CTDepthEnds

/-! A common depth at every step of each open charged line. No
independence of the contact radii, transfer variables or endpoints. -/
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

namespace CTRootedSource
variable (U : CTRootedSource Q P K) (D : CTDepthModel ι) (e : CTExternal ι Q P K)

def opened (r : CTDepth) := (U.action (D.M r).rooted).fullShift

def openDepthRoute (w : CTVariation P) (i : K) (r : CTDepth) (q : Q) :=
  (U.opened D r).openRoute (e.ends.reducedPhase q) q (e.root q) w i e.column

theorem route_budget [Nonempty ι] (hU : U.straight) (w : CTVariation P) (i : K) :
    CTBudget (fun r q => ‖U.openDepthRoute D e w i r q‖) := by
  have hg (l : K) : CTBudget (fun r q => ‖(U.opened D r).green l q (e.root q)‖) := by
    refine (CTBudget.const D.m⁻¹).mono ?_
    intro r q
    let x := e.root q + U.shift l q
    let B := (((D.M r).rooted.data x.2).scale 1)
    have h := (B.resolvent_bound (D.M r).mass_pos x.1).trans
      (twoBand_resolvent_bound (D.M r).mass_pos 0 x.1).2
    rw [← D.mass r]
    exact h
  induction w generalizing i with
  | root vs =>
    obtain ⟨C,hc⟩ := (e.ends.reduced_jets vs).2
    let E : Mat := if i=e.column then 1 else 0
    refine ((hg i).mul (CTBudget.const (|C| * ‖E‖)) (fun _ _ => by positivity)).mono ?_
    intro r q
    rw [openDepthRoute,CTShift.openRoute]
    apply (norm_mul_le _ _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((hc q).trans (le_abs_self _)) (norm_nonneg E)) (norm_nonneg _)
  | neg w ih =>
    exact (ih i).mono fun r q => (norm_neg _).le
  | add a b ha hb =>
    exact ((ha i).add (hb i)).mono fun r q => norm_add_le _ _
  | insert v vs b ih =>
    let T := Finset.univ.image (U.target i)
    let F := fun k (r : CTDepth) (q : Q) =>
      (U.opened D r).green i q (e.root q) * ctJet (v::vs) ((U.opened D r).D i k q (e.root q)) 0 *
        U.openDepthRoute D e b k r q
    have hF (k) : CTBudget (fun r q => ‖F k r q‖) := by
      have hv := (U.operator_budget D hU v vs i k).comp
        (fun _ (q : Q) => (q,e.root q,⟨1,Set.right_mem_Icc.mpr zero_le_one⟩))
      refine (((hg i).mul hv (fun _ _ => norm_nonneg _)).mul (ih k) (fun _ _ => norm_nonneg _)).mono ?_
      intro r q
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    refine (CTBudget.sum T (F:=fun k r q => ‖F k r q‖) hF).mono ?_
    intro r q
    rw [openDepthRoute,CTShift.openRoute]
    exact norm_sum_le T (fun k => F k r q)

theorem open_budget [Nonempty ι] (hU : U.straight) :
    CTBudget (fun r q => ‖(U.action (D.M r).rooted).openRow e q‖) := by
  apply (U.route_budget D e hU (.mixed e.labels) e.row).mono
  intro r q
  unfold CTAction.openRow CTShift.openAmplitude
  apply (norm_inner_le_norm _ _).trans
  rw [(e.bra q).property,one_mul]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [(e.ket q).property,mul_one]
  exact le_rfl

end CTRootedSource
end UV.SectorPlane
