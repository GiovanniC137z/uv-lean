import UV.SpinGapClosed
import UV.SpinGapExistence

/-! Uniqueness of the variational heat.
The midpoint deficit controls convergence of any two minimizing
sequences. Density gives uniqueness of the entire bounded resolvent.
The resulting Euler limits agree at every positive time. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open scoped InnerProductSpace
namespace Potential

variable (p : Potential)

theorem objective_midpoint {t : ℝ} (ht : 0 < t) (f : RealRadialL2) (x y : State) :
    4*objective t f ((1/2:ℝ) • (x+y)) + ‖x.fst-y.fst‖^2 ≤
      2*objective t f x + 2*objective t f y := by
  have h := parallelogram_law_with_norm ℝ (x.fst-f) (y.fst-f)
  rw [show x.fst-f-(y.fst-f) = x.fst-y.fst by abel] at h
  have h' := parallelogram_law_with_norm ℝ x.snd y.snd
  have he : (1/2:ℝ) • (x.fst+y.fst)-f = (1/2:ℝ) • ((x.fst-f)+(y.fst-f)) := by module
  unfold objective
  rw [WithLp.smul_fst,WithLp.smul_snd,WithLp.add_fst,WithLp.add_snd,he,
    norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [h,congrArg (t * ·) h',mul_nonneg ht.le (sq_nonneg ‖x.snd-y.snd‖)]

theorem action_midpoint {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (hf : Continuous f)
    (u v : radialTests) :
    4*action p.V t f ((1/2:ℝ) • (u+v)) + ‖radialTestEmbedding u-radialTestEmbedding v‖^2 ≤
      2*action p.V t f u + 2*action p.V t f v := by
  rw [←p.objective_lift _ _ hf,←p.objective_lift _ _ hf,←p.objective_lift _ _ hf,
    p.lift_smul,p.lift_add]
  exact objective_midpoint ht (regularRadial f hf) (p.lift u) (p.lift v)

theorem resolvent_unique {t : ℝ} (ht : 0 < t)
    {R S : RealRadialL2 →L[ℝ] RealRadialL2} (hR : FriedrichsResolvent p.V t R)
    (hS : FriedrichsResolvent p.V t S) : R = S := by
  apply ContinuousLinearMap.ext
  intro x
  apply closure_minimal (t:= {z | R z = S z}) _ (isClosed_eq R.continuous S.continuous)
    (radialTestRange_dense x)
  rintro _ ⟨f,rfl⟩
  let F := regularRadial f f.property.1.continuous
  obtain ⟨u,hu,hU⟩ := hR f f.property.1.continuous
  obtain ⟨v,hv,hV⟩ := hS f f.property.1.continuous
  change R F = S F
  by_contra hne
  let ε := ‖R F - S F‖^2/8
  have hε : 0 < ε := div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (by norm_num)
  have h : ‖R F - S F‖^2 ≤ 4 * ε := by
    apply le_of_tendsto ((hu.sub hv).norm.pow 2)
    filter_upwards [hU ε hε,hV ε hε] with n h₁ h₂
    let w := (1/2:ℝ) • (u n+v n)
    have hm := p.action_midpoint ht f f.property.1.continuous (u n) (v n)
    change ‖radialTestEmbedding (u n)-radialTestEmbedding (v n)‖^2 ≤ _
    linarith only [hm,h₁ w,h₂ w]
  unfold ε at *
  linarith

theorem heat_unique {H K : ℝ → RealRadialL2 →L[ℝ] RealRadialL2}
    (hH : FriedrichsHeat p.V H) (hK : FriedrichsHeat p.V K) {t : ℝ} (ht : 0 < t) :
    H t = K t := by
  obtain ⟨R,hR,h₁⟩ := hH
  obtain ⟨S,hS,h₂⟩ := hK
  apply ContinuousLinearMap.ext
  intro f
  apply tendsto_nhds_unique _ (h₂ t ht f)
  apply (h₁ t ht f).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hs : 0 < t/n := by positivity
  rw [p.resolvent_unique hs (hR _ hs) (hS _ hs)]

end Potential

theorem pauli_heat_unique {ν β m : ℝ} {s : Fin 2}
    (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 < shiftedPotential ν β m s r)
    {H K : ℝ → RealRadialL2 →L[ℝ] RealRadialL2}
    (hH : PauliHeat ν β m s H) (hK : PauliHeat ν β m s K) {t : ℝ} (ht : 0 < t) :
    H t = K t := by
  have h : exp (-(m*t)) • H t = exp (-(m*t)) • K t :=
    (pauliPotential ν β m s hp).heat_unique (pauliHeat_shift hH) (pauliHeat_shift hK) ht
  exact smul_right_injective _ (exp_pos _).ne' h

end UV.SpinGap
