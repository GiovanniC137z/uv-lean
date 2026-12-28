import UV.OpticalEndpointCircleRun

/-! Detailed balance reverses a whole stationary grid. Every coordinate, including the carried endpoint, is reversed before conditioning. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
attribute [local instance] lawProb
variable {h : ℝ}

open private UV.OpticalPairVolume.start UV.OpticalPairVolume.mstart from UV.NeutralTipRadialGrid

def backward (n : ℕ) (p : NeutralGrid) : NeutralGrid := fun i => p (n-i)
theorem backward_m (n : ℕ) : Measurable (backward n) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

theorem reverse_push (n : ℕ) (p : NeutralGrid) (s : ℝ) :
    backward (n+1) (insert p s) = extend n s (backward n p) := by
  funext i
  by_cases hi : i≤n
  · rw [backward,show n+1-i=n-i+1 by omega,insert_next,extend,if_pos hi]
    rfl
  · rw [backward,show n+1-i=0 by omega,insert_zero,extend,if_neg hi]

theorem traverse (hh : 0<h) (n : ℕ) {f : ℝ→NeutralGrid→ℝ≥0∞}
    (mf : Measurable (Function.uncurry f)) :
    (∫⁻ p, f (p 0) (backward n p) ∂neutralGridLaw h n) =
    ∫⁻ r,∫⁻ u, f r u ∂run h n r ∂law := by
  haveI := neutral_ground_kernel_markov hh
  induction n generalizing f with
  | zero =>
    rw [neutralGridLaw,lintegral_map (show Measurable (fun p : NeutralGrid=> f (p 0) (backward 0 p))
      from mf.comp ((measurable_pi_apply _).prodMk (backward_m _))) UV.OpticalPairVolume.mstart]
    apply lintegral_congr
    intro s
    rw [run,Kernel.lintegral_deterministic]
    rfl
  | succ n ih =>
    haveI := run_prob hh n
    let F (s : ℝ) (u : NeutralGrid) := f s (extend n s u)
    have mF : Measurable (Function.uncurry F) := mf.comp (measurable_fst.prodMk (extend_m n))
    let g (r : ℝ) (v : NeutralGrid) := ∫⁻ s,F s v ∂neutralGroundKernel h r
    have mg : Measurable (Function.uncurry g) := by
      let K : Kernel (ℝ × NeutralGrid) ℝ := (neutralGroundKernel h).comap (Prod.fst : ℝ × NeutralGrid→ℝ) measurable_fst
      exact (mF.comp (measurable_snd.prodMk measurable_fst.snd)).lintegral_kernel_prod_right' (κ:=K)
    let w (r s : ℝ) := ∫⁻ u, F s u ∂run h n r
    have mw : Measurable (Function.uncurry w) := by
      let K : Kernel (ℝ × ℝ) NeutralGrid := (run h n).comap (Prod.fst : ℝ × ℝ→ℝ) measurable_fst
      exact (mF.comp (measurable_fst.snd.prodMk measurable_snd)).lintegral_kernel_prod_right' (κ:=K)
    have m : Measurable (fun p : NeutralGrid=> f (p 0) (backward (n+1) p)) :=
      mf.comp ((measurable_pi_apply _).prodMk (backward_m _))
    rw [grid_succ hh _ m]
    simp only [reverse_push,insert_zero]
    change (∫⁻ p, g (p 0) (backward n p) ∂neutralGridLaw h n)=_
    rw [ih mg]
    calc
      _ = ∫⁻ r,∫⁻ s,w r s ∂neutralGroundKernel h r ∂law := by
        apply lintegral_congr
        intro r
        exact lintegral_lintegral_swap (f:=fun u s=>F s u) (mF.comp measurable_swap).aemeasurable
      _ = _ := by
        rw [reversible hh mw]
        exact lintegral_congr fun s=> (first hh s n (f:=f s)
          (mf.comp (measurable_const.prodMk measurable_id))).symm

theorem joint (hh : 0<h) (n : ℕ) :
    (neutralGridLaw h n).map (fun p=>(p 0,backward n p))=law ⊗ₘ run h n := by
  haveI := run_prob hh n
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf ((measurable_pi_apply 0).prodMk (backward_m n)),Measure.lintegral_compProd mf]
  exact traverse hh n (f:=fun r p=>f (r,p)) mf

end RadialCut

end UV.OpticalMoment
