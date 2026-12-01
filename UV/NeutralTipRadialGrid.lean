import UV.NeutralTipHeatIncrement
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Stationary finite radial grids and exact compatibility under bisection.
A grid lists its most recent sample first. Coordinates beyond the number
of steps repeat the initial sample. -/
noncomputable section
namespace UV.OpticalPairVolume

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
open UV.NeutralTipCharge

abbrev NeutralGrid := ℕ → ℝ

private abbrev groundLaw := quarticRadiusLaw neutralChargeDensity
private local instance : IsProbabilityMeasure groundLaw := neutral_density_data.1

private def start (r : ℝ) : NeutralGrid := fun _ => r
private theorem mstart : Measurable start := measurable_pi_lambda _ fun _ => measurable_id

private def push (p : NeutralGrid × ℝ) : NeutralGrid
  | 0 => p.2
  | i+1 => p.1 i
private theorem mpush : Measurable push :=
  measurable_pi_lambda _ fun i => by
    cases i with
    | zero => exact measurable_snd
    | succ i => exact (measurable_pi_apply i).comp measurable_fst

/-- Retain every other sample, starting with the newest endpoint. -/
def neutralGridEven (p : NeutralGrid) : NeutralGrid := fun i => p (2*i)

theorem neutral_grid_even_measurable : Measurable neutralGridEven :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (2*i)

private theorem even_push (p : NeutralGrid) (r s : ℝ) :
    neutralGridEven (push (push (p,r),s))=push (neutralGridEven p,s) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change push (push (p,r),s) (2*(i+1))=p (2*i)
    rw [show 2*(i+1)=2*i+1+1 by omega]
    rfl

private def step (h : ℝ) : Kernel NeutralGrid NeutralGrid :=
  (Kernel.id ×ₖ (neutralGroundKernel h).comap (fun p : NeutralGrid => p 0)
    (measurable_pi_apply _)).map push

private theorem step_markov {h : ℝ} (hh : 0<h) : IsMarkovKernel (step h) := by
  letI := neutral_ground_kernel_markov hh
  exact Kernel.IsMarkovKernel.map _ mpush

private theorem step_integral {h : ℝ} (hh : 0<h) (p : NeutralGrid)
    (f : NeutralGrid → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ q,f q ∂step h p) = ∫⁻ s,f (push (p,s)) ∂neutralGroundKernel h (p 0) := by
  letI := neutral_ground_kernel_markov hh
  rw [step,Kernel.lintegral_map _ mpush _ mf,Kernel.lintegral_id_prod (f:=fun a => f (push a)) (mf.comp mpush),Kernel.comap_apply]

private theorem step_map_even {h : ℝ} (hh : 0<h) (μ : Measure NeutralGrid) :
    ((step h ∘ₘ (step h ∘ₘ μ)).map neutralGridEven) =
      step (h+h) ∘ₘ μ.map neutralGridEven := by
  apply Measure.ext_of_lintegral
  intro f mf
  let test := fun p => f (neutralGridEven p)
  have mt : Measurable test := mf.comp neutral_grid_even_measurable
  rw [lintegral_map mf neutral_grid_even_measurable,
    Measure.lintegral_bind (step h).aemeasurable mt.aemeasurable,
    Measure.lintegral_bind (step h).aemeasurable mt.lintegral_kernel.aemeasurable,
    Measure.lintegral_bind (step (h+h)).aemeasurable mf.aemeasurable,
    lintegral_map mf.lintegral_kernel neutral_grid_even_measurable]
  apply lintegral_congr
  intro p
  rw [step_integral hh p _ mt.lintegral_kernel,step_integral (add_pos hh hh) _ f mf]
  simp_rw [step_integral hh _ _ mt]
  have m : Measurable (fun s => f (push (neutralGridEven p,s))) :=
    mf.comp (mpush.comp (measurable_const.prodMk measurable_id))
  rw [←neutral_ground_kernel_compose hh hh,Kernel.lintegral_comp _ _ _ m]
  simp only [test,even_push]
  rfl

/-- The stationary law on a grid with step h and n updates. -/
def neutralGridLaw (h : ℝ) : ℕ → Measure NeutralGrid
  | 0 => groundLaw.map start
  | n+1 => step h ∘ₘ neutralGridLaw h n

theorem neutral_grid_probability {h : ℝ} (hh : 0<h) (n : ℕ) :
    IsProbabilityMeasure (neutralGridLaw h n) := by
  induction n with
  | zero => exact Measure.isProbabilityMeasure_map mstart.aemeasurable
  | succ n ih =>
    letI := step_markov hh
    change IsProbabilityMeasure (step h ∘ₘ neutralGridLaw h n)
    infer_instance

/-- Bisection preserves the complete grid law, including every correlation. -/
theorem neutral_grid_even_law {h : ℝ} (hh : 0<h) (n : ℕ) :
    (neutralGridLaw h (2*n)).map neutralGridEven = neutralGridLaw (h+h) n := by
  induction n with
  | zero =>
    change (groundLaw.map start).map neutralGridEven=groundLaw.map start
    rw [Measure.map_map neutral_grid_even_measurable mstart]
    rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    change (step h ∘ₘ (step h ∘ₘ neutralGridLaw h (2*n))).map neutralGridEven=_
    rw [step_map_even hh,ih]
    rfl

private theorem step_head {h : ℝ} (hh : 0<h) (μ : Measure NeutralGrid) :
    (step h ∘ₘ μ).map (fun p => p 0)=neutralGroundKernel h ∘ₘ μ.map (fun p => p 0) := by
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf (measurable_pi_apply 0),Measure.lintegral_bind (f:=fun a : NeutralGrid => f (a 0)) (step h).aemeasurable
    (mf.comp (measurable_pi_apply 0)).aemeasurable,
    Measure.lintegral_bind (neutralGroundKernel h).aemeasurable mf.aemeasurable,
    lintegral_map mf.lintegral_kernel (measurable_pi_apply 0)]
  exact lintegral_congr fun p => step_integral hh p _ (mf.comp (measurable_pi_apply 0))

private theorem grid_head {h : ℝ} (hh : 0<h) (n : ℕ) :
    (neutralGridLaw h n).map (fun p => p 0)=groundLaw := by
  induction n with
  | zero =>
    rw [neutralGridLaw,Measure.map_map (measurable_pi_apply 0) mstart]
    exact Measure.map_id
  | succ n ih =>
    rw [neutralGridLaw,step_head hh,ih]
    exact neutral_ground_kernel_stationary hh

private theorem step_lag {h : ℝ} (hh : 0<h) (μ : Measure NeutralGrid) (i : ℕ) :
    (step h ∘ₘ μ).map (fun p => (p (i+2),p (i+1))) = μ.map (fun p => (p (i+1),p i)) := by
  apply Measure.ext_of_lintegral
  intro f mf
  have m (j k : ℕ) : Measurable (fun p : NeutralGrid => (p j,p k)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  rw [lintegral_map mf (m ..),Measure.lintegral_bind (f:=fun a : NeutralGrid => f (a (i+2),a (i+1))) (step h).aemeasurable (mf.comp (m (i+2) (i+1))).aemeasurable,
    lintegral_map mf (m ..)]
  apply lintegral_congr
  intro p
  rw [step_integral hh p (fun q => f (q (i+2),q (i+1))) (mf.comp (m (i+2) (i+1)))]
  letI := (neutral_ground_kernel_markov hh).isProbabilityMeasure (p 0)
  simp [push]

/-- The two radii of each actual step have the stationary two-time law,
with the older radius in the first coordinate. -/
theorem neutral_grid_edge {h : ℝ} (hh : 0<h) {i n : ℕ} (hi : i<n) :
    (neutralGridLaw h n).map (fun p => (p (i+1),p i))=neutralGroundPairLaw h := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | succ i => rw [neutralGridLaw,step_lag hh,ih (by omega)]
    | zero =>
      letI := neutral_ground_kernel_markov hh
      apply Measure.ext_of_lintegral
      intro f mf
      have m : Measurable (fun p : NeutralGrid => (p 1,p 0)) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      rw [neutralGridLaw,lintegral_map mf m,Measure.lintegral_bind (f:=fun a : NeutralGrid => f (a 1,a 0)) (step h).aemeasurable (mf.comp m).aemeasurable,
        neutralGroundPairLaw,Measure.lintegral_compProd mf]
      change _ = ∫⁻ a, ∫⁻ b, f (a,b) ∂neutralGroundKernel h a ∂groundLaw
      rw [←grid_head hh n,lintegral_map mf.lintegral_kernel_prod_right' (measurable_pi_apply 0)]
      exact lintegral_congr fun p => step_integral hh p _ (mf.comp m)

end UV.OpticalPairVolume
