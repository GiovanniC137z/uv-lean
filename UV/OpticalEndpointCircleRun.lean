import UV.OpticalEndpointCircleBalance

/-! Propagation from a specified value at the cut. Appending and prepending a link give the same kernel, allowing reversal at either end. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
open private UV.OpticalPairVolume.start UV.OpticalPairVolume.mstart UV.OpticalPairVolume.push
  UV.OpticalPairVolume.mpush UV.OpticalPairVolume.step UV.OpticalPairVolume.step_markov
  UV.OpticalPairVolume.step_integral from UV.NeutralTipRadialGrid
attribute [local instance] lawProb
variable {h : ℝ}

def run (h : ℝ) : ℕ → Kernel ℝ NeutralGrid
  | 0 => Kernel.deterministic UV.OpticalPairVolume.start UV.OpticalPairVolume.mstart
  | n+1 => UV.OpticalPairVolume.step h ∘ₖ run h n

theorem run_prob (hh : 0<h) (n : ℕ) : IsMarkovKernel (run h n) := by
  haveI := UV.OpticalPairVolume.step_markov hh
  induction n with
  | zero => rw [run];infer_instance
  | succ n ih => rw [run];infer_instance

def insert (p : NeutralGrid) (s : ℝ) := UV.OpticalPairVolume.push (p,s)
theorem insert_m : Measurable (Function.uncurry insert) := UV.OpticalPairVolume.mpush
theorem insert_zero (p : NeutralGrid) (s : ℝ) : insert p s 0=s := rfl
theorem insert_next (p : NeutralGrid) (s : ℝ) (j : ℕ) : insert p s (j+1)=p j := rfl

theorem run_succ (hh : 0<h) (n : ℕ) (r : ℝ) {f : NeutralGrid→ℝ≥0∞} (m : Measurable f) :
    (∫⁻ v,f v ∂run h (n+1) r) =
    ∫⁻ p,∫⁻ s,f (insert p s) ∂neutralGroundKernel h (p 0) ∂run h n r := by
  rw [run,Kernel.lintegral_comp _ _ _ m]
  exact lintegral_congr fun p=>UV.OpticalPairVolume.step_integral hh p _ m

theorem grid_succ (hh : 0<h) (n : ℕ) {f : NeutralGrid→ℝ≥0∞} (m : Measurable f) :
    (∫⁻ v,f v ∂neutralGridLaw h (n+1))=
    ∫⁻ p,∫⁻ s,f (insert p s) ∂neutralGroundKernel h (p 0) ∂neutralGridLaw h n := by
  rw [neutralGridLaw,Measure.lintegral_bind (UV.OpticalPairVolume.step h).aemeasurable m.aemeasurable]
  exact lintegral_congr fun p=>UV.OpticalPairVolume.step_integral hh p _ m

def extend (n : ℕ) (r : ℝ) (p : NeutralGrid) : NeutralGrid := fun i=> if i≤n then p i else r

theorem extend_m (n : ℕ) : Measurable (Function.uncurry (extend n)) := by
  apply measurable_pi_lambda
  intro i
  by_cases e : i≤n
  · simp only [Function.uncurry,extend,if_pos e];exact (measurable_pi_apply i).comp measurable_snd
  · simp only [Function.uncurry,extend,if_neg e];exact measurable_fst

theorem extend_push (n : ℕ) (r : ℝ) (u : NeutralGrid) (s : ℝ) :
    extend (n+1) r (insert u s)=insert (extend n r u) s := by
  funext i
  cases i with
  | zero => simp [extend,insert_zero]
  | succ i => simp only [extend,insert_next,Nat.succ_le_succ_iff]

theorem link_m (hh : 0<h) {f : NeutralGrid→ℝ≥0∞} (m : Measurable f) :
    Measurable (fun p : NeutralGrid=> ∫⁻ s,f (insert p s) ∂neutralGroundKernel h (p 0)) := by
  haveI := neutral_ground_kernel_markov hh
  let K := (neutralGroundKernel h).comap (fun p : NeutralGrid=>p 0) (measurable_pi_apply _)
  exact (m.comp insert_m).lintegral_kernel_prod_right' (κ:=K)

theorem first (hh : 0<h) (r : ℝ) (n : ℕ) {f : NeutralGrid→ℝ≥0∞} (m : Measurable f) :
    (∫⁻ v,f v ∂run h (n+1) r) =
    ∫⁻ s,∫⁻ u,f (extend n r u) ∂run h n s ∂neutralGroundKernel h r := by
  induction n generalizing f with
  | zero =>
    rw [run_succ hh _ _ m,run,Kernel.lintegral_deterministic]
    apply lintegral_congr
    intro s
    rw [Kernel.lintegral_deterministic]
    congr 1
    funext i
    cases i with
    | zero => exact (if_pos le_rfl).symm
    | succ i => exact (if_neg (Nat.not_succ_le_zero _)).symm
  | succ n ih =>
    rw [run_succ hh _ _ m,ih (link_m hh m)]
    apply lintegral_congr
    intro s
    have me : Measurable (fun u=>f (extend (n+1) r u)) :=
      m.comp ((extend_m _).comp (measurable_const.prodMk measurable_id))
    rw [run_succ hh _ _ me]
    apply lintegral_congr
    intro p
    simp only [extend_push,show extend n r p 0=p 0 from if_pos (Nat.zero_le n)]

end RadialCut

end UV.OpticalMoment
