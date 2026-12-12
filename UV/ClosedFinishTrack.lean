import UV.ClosedFinishSpectral
/-! Positions in the lifted number-conserving history. The active
position at a chord start contains precisely the earlier jumps. The
spectator stays fixed, and the Coulomb readout follows the relative
position throughout the slab. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.RevisionSpectrum UV.MarkedRoot.OrderedAction
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

open private fourierPoint feature_lp measurable_feature current_norm_sq from UV.ClosedFinishSpectral

variable {d T κ:ℝ} {h:ℕ}

private theorem feature_sum (hd : 0<d) (p:Fin h→Visit) (s:Finset (Fin h)) :
    ∀ᵐ ν ∂frequencyLaw, (∑ i∈s,slabCurrent hd (p i)) ν =
      ∑ i∈s,fourierPoint hd (p i) ν := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s ne ih =>
    simp only [Finset.sum_insert ne]
    filter_upwards [Lp.coeFn_add (slabCurrent hd (p i)) (∑ j∈s,slabCurrent hd (p j)),
      (feature_lp hd (p i)).coeFn_toLp,ih] with ν a b c
    rw [a,Pi.add_apply,c,slabCurrent,b]

theorem measurable_current_energy {X:Type*} [MeasurableSpace X] (hd:0<d)
    (p:Fin h→X→Visit) (mp:∀ i,Measurable (p i)) :
    Measurable (fun x => ‖∑ i,slabCurrent hd (p i x)‖^2/2) := by
  let f := fun q:X × ℝ => ∑ i,fourierPoint hd (p i q.1) q.2
  have m : StronglyMeasurable f := Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ =>
    (measurable_feature hd).comp_measurable (((mp i).comp measurable_fst).prodMk measurable_snd)
  have a := ((m.norm.pow 2).integral_prod_right' (ν:=frequencyLaw)).measurable
  apply Measurable.div_const
  convert a using 1
  funext x
  rw [current_norm_sq]
  exact integral_congr_ae ((feature_sum hd (fun i => p i x) Finset.univ).mono
    fun ν e => congrArg (fun y:MaxwellModes => ‖y‖^2) e)

abbrev MarkedTimes (T:ℝ) (h:ℕ) := (Fin h→ℝ) × SlabMarks T

def hopLift (i:Fin h) (q:MarkedTimes T h) :=
  sqrt (q.2.1.val (q.1 i)) • q.2.2.1 i.val

def hopStart (i:Fin h) (q:MarkedTimes T h) :=
  q.2.2.2.1 + ∑ j∈Finset.Iio i,hopLift j q

def slabSeparation (q:MarkedTimes T h) (s:ℝ) : Spatial :=
  q.2.2.2.1 + (∑ j, if q.1 j<s then hopLift j q else 0) - q.2.2.2.2

def slabVisit (i:Fin h) (q:MarkedTimes T h) : Visit :=
  (q.1 i,q.2.1.val (q.1 i),hopStart i q,q.2.2.1 i.val)

def pathCurrent (hd:0<d) (τ:Fin h→ℝ) (i:Fin h) (q:SlabMarks T) := slabCurrent hd (slabVisit i (τ,q))

def pathGauss (d:ℝ) (τ:Fin h→ℝ) (q:SlabMarks T) :=
  physicalGauss d Prod.fst (fun p:SlabMarks T × ℝ => slabSeparation (τ,p.1) p.2) q

def pathCost (hd:0<d) (τ:Fin h→ℝ) (q:SlabMarks T) :=
  (halfEnergy (fun w=>∑ i,pathCurrent hd τ i w) q + pathGauss d τ q).toNNReal

private theorem eval_mark_meas (i:Fin h) :
    Measurable (fun q:MarkedTimes T h=>q.2.1.val (q.1 i)) :=
  (continuous_eval.comp ((continuous_subtype_val.comp continuous_snd.fst).prodMk
    ((continuous_apply i).comp continuous_fst))).measurable

@[fun_prop] theorem hop_lift_meas (i:Fin h) : Measurable (@hopLift T h i) :=
  (continuous_sqrt.measurable.comp (eval_mark_meas i)).smul
    ((measurable_pi_apply i.val).comp measurable_snd.snd.fst)

@[fun_prop] theorem slab_visit_meas (i:Fin h) : Measurable (@slabVisit T h i) := by
  have ms : Measurable (@hopStart T h i) :=
    measurable_snd.snd.snd.fst.add (Finset.measurable_sum _ fun j _ => hop_lift_meas j)
  exact ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((eval_mark_meas i).prodMk (ms.prodMk ((measurable_pi_apply i.val).comp measurable_snd.snd.fst)))

theorem separation_meas : Measurable (fun p : MarkedTimes T h × ℝ => slabSeparation p.1 p.2) := by
  unfold slabSeparation
  apply Measurable.sub _ (by fun_prop)
  apply Measurable.add (by fun_prop)
  apply Finset.measurable_sum
  intro j _
  exact ((hop_lift_meas j).comp measurable_fst).ite
    (measurableSet_lt ((measurable_pi_apply j).comp measurable_fst.fst) measurable_snd) measurable_const

theorem path_cost_meas (hT : 0<T) (hd : 0<d) :
    Measurable (fun p:MarkedTimes T h => pathCost hd p.1 p.2) := by
  have a := measurable_current_energy hd (@slabVisit T h) (fun i => slab_visit_meas i)
  have b := measurable_coulomb_after (V:=(2*π/d)^3) hT.le (fun _=>d) (fun _=>0)
    (fun p:MarkedTimes T h => p.2.1) (fun q=>slabSeparation q.1 q.2)
    measurable_const measurable_snd.fst separation_meas
  exact (a.add b).real_toNNReal

private def pushKernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure Y) [IsProbabilityMeasure μ] (f:X→Y→ℝ≥0)
    (hf : Measurable (fun q:X×Y=>f q.1 q.2)) : Kernel X ℝ≥0 where
  toFun x := μ.map (f x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S mS
    have g (x:X) : Measurable (f x) := hf.comp measurable_prodMk_left
    change Measurable (fun x => μ.map (f x) S)
    convert measurable_measure_prodMk_left (ν:=μ) (hf mS) using 1
    funext x
    exact Measure.map_apply (g x) mS

def pathKernel (hT:0<T) (hd:0<d) (hk:0<κ) (h:ℕ) : TimeCostKernel h :=
  pushKernel (slabMarksLaw hT hk d) (pathCost hd) (path_cost_meas hT hd)

theorem path_kernel_eq (hT:0<T) (hd:0<d) (hk:0<κ) (τ:Fin h→ℝ) :
    pathKernel hT hd hk h τ = (slabMarksLaw hT hk d).map (pathCost hd τ) := rfl

instance (hT:0<T) (hd:0<d) (hk:0<κ) (h:ℕ) : IsMarkovKernel (pathKernel hT hd hk h) := by
  constructor
  intro τ
  rw [path_kernel_eq]
  have e : Measurable (@pathCost d T h hd τ) := by
    simpa only [Function.comp_def] using (path_cost_meas hT hd).comp (measurable_prodMk_left (x:=τ))
  exact Measure.isProbabilityMeasure_map e.aemeasurable

end UV.SeamResummed
