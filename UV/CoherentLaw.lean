import UV.CoherentAmplitude
import Mathlib.Probability.Independence.Basic

/-! Product innovations, stationary law and one-step contraction of the probability space. Integrating a transition has the exact stated Gaussian marginal. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



open ProbabilityTheory
def innovations (w : ℝ) (h n : ℕ) := Measure.pi (fun _ : Fin h => stationary w n)

theorem independent (hw : 0<w) (h n : ℕ) :
    iIndepFun (fun i (z : Fin h → Space n) => z i) (innovations w h n) ∧
      ∀ i,MeasurePreserving (fun z => z i) (innovations w h n) (stationary w n) := by
  letI := stationary_probability hw n
  exact ⟨iIndepFun_pi (μ:=fun _ => stationary w n) (X:=fun _ => id) (fun _ => aemeasurable_id),
    measurePreserving_eval (fun _ => stationary w n)⟩

theorem step_law (hw : 0<w) (ht : 0≤T) (n : ℕ) :
    MeasurePreserving (Function.uncurry (stepPosition w T)) ((stationary w n).prod (stationary w n))
      (stationary w n) := by
  letI := stationary_probability hw n
  have hm : Measurable (Function.uncurry (stepPosition (n:=n) w T)) := by
    unfold Function.uncurry stepPosition
    fun_prop
  refine ⟨hm,Measure.ext_of_charFun (funext fun k => ?_)⟩
  rw [charFun_apply,charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
  let F := fun p : Space n × Space n => phase k (stepPosition w T p.1 p.2)
  have hi : Integrable F ((stationary w n).prod (stationary w n)) :=
    (integrable_const (1:ℝ)).mono' (by unfold F phase stepPosition; fun_prop)
      (.of_forall fun _ => (norm_phase _ _).le)
  change (∫ p,F p ∂_) = ∫ x,phase k x ∂_
  rw [integral_prod _ hi,characteristic hw]
  unfold F
  simp_rw [innovation hw ht]
  rw [integral_mul_const,characteristic hw,←Complex.ofReal_mul,←exp_add,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,spread]
  congr 2
  ring

def rebase (w T : ℝ) (z : Fin (h+2) → Space n) : Fin (h+1) → Space n :=
  Fin.cons (stepPosition w T (z 0) (z 1)) (tail (tail z))

theorem rebase_law (hw : 0<w) (ht : 0≤T) (h n : ℕ) :
    MeasurePreserving (rebase w T) (innovations w (h+2) n) (innovations w (h+1) n) := by
  letI := stationary_probability hw n
  let μ := stationary w n
  have s (m : ℕ) := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0
  have d := (MeasurePreserving.id μ).prod (s h)
  have v := (measurePreserving_prodAssoc μ μ (Measure.pi (fun _ : Fin h => μ))).symm
  have g := (step_law hw ht n).prod (MeasurePreserving.id (Measure.pi (fun _ : Fin h => μ)))
  have e := (s h).symm.comp (g.comp (v.comp (d.comp (s (h+1)))))
  convert e using 1
  funext z
  simp [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,
    MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,Function.uncurry,rebase]
  exact ⟨rfl,rfl⟩

end UV.CoherentVisit
