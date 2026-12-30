import UV.MovingBarrier
import UV.CompletionWeightedRadialTrialBound

/-! A fixed outer interval gives a uniform energy bound for the actual positive normalized Friedrichs ground state. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


theorem ground_window (D : SourceFiniteCurvatureProfile f g) (hq : 0<q)
    (hb : 0<b) (hb1 : b≤1)
    (hw : ∀ y∈Icc (1-b) 1,(1/2:ℝ)≤f y ∧ f y≤3/2) :
    let F := profileExtension f
    let H := radialOperator D q hq
    let E := ‖green D q hq‖⁻¹
    E≤3*π^2/b^2+4*q^2 ∧ ∃ ψ η : ℝ → ℝ, Continuous ψ ∧ ψ 0=0 ∧ ψ 1=0 ∧
      (∀ r ∈ Ioo (0:ℝ) 1, 0<ψ r) ∧ (∫ r, F r * ψ r ^ 2 ∂radialMeasure)=1 ∧
      (∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt ψ ((F r)⁻¹ * η r) r) ∧
      (∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt η ((q^2*(F r)⁻¹-E*F r)*ψ r) r) ∧
      (∃ w : H.domain, ‖(w : RealRadialL2)‖=1 ∧ H w=E • (w:RealRadialL2) ∧
        ∀ᵐ r ∂radialMeasure, (w : RealRadialL2) r = sqrt (f r) * ψ r) ∧
      ∀ w : H.domain, E*‖(w:RealRadialL2)‖^2 ≤ inner ℝ (H w) (w:RealRadialL2) := by
  intro F H E
  have hf := extension_continuous D
  have fp := extension_positive D
  obtain ⟨ψ,η,hψ,zψ,eψ,hp,nψ,dψ,dη,⟨w,hw',we,wr⟩,least⟩ := positive_ground_flux F hf fp hq
    (action_positive D).le (extension_action_bound D) (extension_C1_interior D) (extension_clock_tip D)
  refine ⟨?_,ψ,η,hψ,zψ,eψ,hp,nψ,dψ,dη,⟨w,hw',we,?_⟩,least⟩
  · refine UV.WeightedRadialTrial.lowest_energy_le_outer_sine F hf (fun y hy => fp y hy.1)
      q E (inv_nonneg.mpr (norm_nonneg _)) hb hb1 ?_ ?_
    · intro y hy
      rw [show F y=f y from profileExtension_eq f ⟨(sub_nonneg.mpr hb1).trans hy.1,hy.2⟩]
      exact hw y hy
    · intro θ
      let v : H.domain := ⟨weightedTestEmbedding F hf θ,
        weightedRadialOperator_test_mem _ hf (extension_C1_interior D)
          fp hq (action_positive D).le (extension_action_bound D) θ⟩
      calc
        _ = E * ‖(v : RealRadialL2)‖ ^ 2 := by
          dsimp only [v,F]
          rw [test_embedding_eq_weightedStateVector,extension_norm_preserved D]
          congr 1
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [profileExtension_eq f ⟨hy.1.le,hy.2⟩]
        _ ≤ inner ℝ (H v) (v:RealRadialL2) := least v
        _ = _ := weightedRadialOperator_test_energy _ hf (extension_C1_interior D)
          fp hq (action_positive D).le (extension_action_bound D) θ
  · filter_upwards [wr,ae_restrict_mem measurableSet_Ioc] with y hy h
    simpa only [F,profileExtension_eq f ⟨h.1.le,h.2⟩] using hy

end UV.MovingCollar
