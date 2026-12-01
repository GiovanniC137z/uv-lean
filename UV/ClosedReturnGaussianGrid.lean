import UV.ClosedReturnDirichletPaths
import Mathlib.Probability.Independence.Integration

/-! Deterministic-time transition identities from independent Gaussian
increments. The history can contain all earlier mesh observations. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory MeasureTheory.Measure ProbabilityTheory Set UV.SeamResummed UV.OpticalPairVolume
open scoped ENNReal

private theorem shifted_indicator {t : ℝ} (ht : 0<t) (B : Set FiveSpace) (mB : MeasurableSet B) (x : FiveSpace) :
    (∫ v, B.indicator (fun _ => (1:ℝ)) (x+v) ∂fiveHeatLaw t 0) =
      ∫ y in B, fiveHeatDensity (2*sqrt t) x y := by
  have sp : 0<2*sqrt t := by positivity
  unfold fiveHeatLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold fiveHeatDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_indicator mB]
  have changeVar := (measurePreserving_add_left (volume : Measure FiveSpace) x).integral_comp
    (Homeomorph.addLeft x).measurableEmbedding (B.indicator (fiveHeatDensity (2*sqrt t) x))
  rw [←changeVar]
  apply integral_congr_ae; apply ae_of_all; intro v
  by_cases mem : x+v∈B
  · simp [mem,smul_eq_mul,fiveHeatDensity,add_sub_cancel_left]; positivity
  · simp [mem]

/-- Any event measurable in the observed finite history admits the usual
translated heat transition to the endpoint. Independence and the law of
the increment determine the transition without a stopping-time hypothesis. -/
theorem gaussian_history_transition {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P] (history : Ω→H) (mh : Measurable history)
    (center : H→FiveSpace) (mc : Measurable center) (inc : Ω→FiveSpace) (mi : Measurable inc)
    {t : ℝ} (ht : 0<t) (ind : IndepFun history inc P) (law : P.map inc = fiveHeatLaw t 0)
    {C : Set H} (mC : MeasurableSet C) {B : Set FiveSpace} (mB : MeasurableSet B) :
    P.real (history ⁻¹' C ∩ (fun ω => center (history ω)+inc ω) ⁻¹' B) =
      ∫ ω in history ⁻¹' C, ∫ y in B, fiveHeatDensity (2*sqrt t) (center (history ω)) y ∂volume ∂P := by
  let U := (Prod.fst ⁻¹' C) ∩ ((fun z : H×FiveSpace => center z.1+z.2) ⁻¹' B)
  have mU : MeasurableSet U := (measurable_fst mC).inter (((mc.comp measurable_fst).add measurable_snd) mB)
  let G := U.indicator (fun _ => (1:ℝ))
  have mg : Measurable G := measurable_const.indicator mU
  let J := fun ω => (history ω,inc ω)
  have mJ : Measurable J := mh.prodMk mi
  letI := five_heat_probability ht (0:FiveSpace)
  have rep := (indepFun_iff_map_prod_eq_prod_map_map mh.aemeasurable mi.aemeasurable).mp ind
  rw [law] at rep
  have eq : (∫ ω,G (J ω) ∂P) = ∫ z,G z ∂(P.map history).prod (fiveHeatLaw t 0) := by
    rw [←rep]; exact (integral_map mJ.aemeasurable mg.aestronglyMeasurable).symm
  have total : Integrable G ((P.map history).prod (fiveHeatLaw t 0)) := (integrable_const (1:ℝ)).indicator mU
  rw [integral_prod G total] at eq
  have innerEq (h : H) : (∫ v,G (h,v) ∂fiveHeatLaw t 0) =
      C.indicator (fun z => ∫ y in B, fiveHeatDensity (2*sqrt t) (center z) y) h := by
    by_cases hc : h∈C
    · rw [indicator_of_mem hc,←shifted_indicator ht B mB]
      apply integral_congr_ae; apply ae_of_all; intro v
      by_cases hB : center h+v∈B <;> simp [G,U,hc,hB]
    · simp [G,U,hc]
  rw [integral_map mh.aemeasurable mg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable] at eq
  simp_rw [innerEq] at eq
  have evt : MeasurableSet (history ⁻¹' C ∩ (fun ω => center (history ω)+inc ω) ⁻¹' B) := (mh mC).inter (((mc.comp mh).add mi) mB)
  rw [←integral_indicator_one (μ:=P) evt,←integral_indicator (mh mC)]
  exact eq

/-- The radial-to-interior lower bound from free Gaussian increments and
continuous paths. The confined event lies strictly inside the Dirichlet unit
ball. The Gaussian increment from each deterministic mesh time is independent
of all observed positions up to and including that time. -/
theorem gaussian_confined_endpoint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ → FiveSpace)
    (mx : ∀ t, Measurable (fun ω => X ω t)) {T a : ℝ} (hT : 0<T)
    (paths : ∀ ω, ContinuousOn (X ω) (Icc 0 T))
    (ha : 0<a) (cap : a≤1/16) (time : 2*sqrt T ∈ Icc a (2*a))
    (start : FiveSpace) (near : ‖start‖≤a/2)
    (terminal : P.map (fun ω => X ω T-start) = fiveHeatLaw T 0)
    (increments : ∀ n>0, ∀ j<n,
      let past := fun ω (i : Fin (j+1)) => X ω (sampleTime T n i)
      let Δ := fun ω => X ω T-X ω (sampleTime T n j)
      IndepFun past Δ P ∧ P.map Δ = fiveHeatLaw (T-sampleTime T n j) 0)
    (B : Set FiveSpace) (mB : MeasurableSet B) (inside : ∀ y∈B, ‖y‖≤a/2) (finite : volume B≠⊤) :
    volume.real B*(384/heatConstant) ≤
      P.real ({ω | ∀ t ∈ Icc 0 T, ‖X ω t‖≤3/4} ∩ ((fun ω => X ω T) ⁻¹' B)) := by
  apply confined_transition_lower P X mx hT paths ha cap time start near B mB inside finite
  · have shift := shifted_indicator hT B mB start
    have mf : Measurable (fun v : FiveSpace => B.indicator (fun _ => (1:ℝ)) (start+v)) :=
      (measurable_const.indicator mB).comp (measurable_const.add measurable_id)
    rw [←terminal,integral_map ((mx T).sub_const start).aemeasurable mf.aestronglyMeasurable] at shift
    rw [←integral_indicator_one (μ:=P) (mx T mB)]
    convert shift using 1
    apply integral_congr_ae; apply ae_of_all; intro ω
    by_cases e : X ω T∈B <;> simp [e]
  · intro n hn j hj
    let grid := fun i ω => X ω (sampleTime T n i)
    let past := fun ω (i : Fin (j+1)) => grid i ω
    let center := fun v : Fin (j+1) → FiveSpace => v (Fin.last j)
    let Δ := fun ω => X ω T-grid j ω
    let C := {v : Fin (j+1) → FiveSpace | (∀ i : Fin j, ‖v i.castSucc‖≤3/4) ∧ 3/4<‖center v‖}
    have mC : MeasurableSet C := by
      simp only [C,setOf_and,setOf_forall]
      exact (MeasurableSet.iInter (fun i : Fin j => measurableSet_le
      ((measurable_pi_apply i.castSucc).norm) measurable_const)).inter (measurableSet_lt measurable_const (measurable_pi_apply (Fin.last j)).norm)
    have eq : past ⁻¹' C = prefixWindow grid j \ prefixWindow grid (j+1) := by
      ext ω
      change ((∀ i : Fin j, ‖grid i ω‖≤3/4) ∧ 3/4<‖grid j ω‖) ↔ _
      constructor
      · intro ⟨a,b⟩
        exact ⟨fun i hi => a ⟨i,hi⟩,fun h => (not_le_of_gt b) (h j (by omega))⟩
      · intro ⟨a,b⟩
        refine ⟨fun i => a i i.isLt,?_⟩
        by_contra! lo
        exact b (fun i hi => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl; exact a i h; exact lo)
    have pos : 0<T-sampleTime T n j := by
      unfold sampleTime; rw [sub_pos,div_lt_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hj) hT
    have g := gaussian_history_transition P past (measurable_pi_lambda _ fun _ => mx _) center
      (measurable_pi_apply _) Δ ((mx T).sub (mx _)) pos (increments n hn j hj).1 (increments n hn j hj).2 mC mB
    rw [eq] at g
    simpa only [center,past,Δ,Fin.val_last,add_sub_cancel] using g

/-- The set estimates give a single lower bound on the endpoint measure.
Pushing it forward by the norm keeps every radial endpoint restriction. -/
theorem confined_radial_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (survive : Set Ω)
    (endpt : Ω → FiveSpace) (me : Measurable endpt) (a : ℝ)
    (lower : ∀ B : Set FiveSpace, MeasurableSet B → (∀ y∈B, ‖y‖≤a/2) → volume B≠⊤ →
      volume.real B*(384/heatConstant) ≤ P.real (survive ∩ endpt ⁻¹' B)) :
    let ball := Metric.closedBall (0 : FiveSpace) (a/2)
    let reference := ENNReal.ofReal (384/heatConstant) • volume.restrict ball
    let endpointLaw := (P.restrict survive).map endpt
    reference ≤ endpointLaw ∧
      reference.map (fun y : FiveSpace => ‖y‖) ≤ endpointLaw.map (fun y => ‖y‖) := by
  intro ball reference endpointLaw
  have dom : reference ≤ endpointLaw := by
    apply Measure.le_iff.mpr
    intro B mB
    let D := B ∩ ball
    have mD : MeasurableSet D := mB.inter Metric.isClosed_closedBall.measurableSet
    have fin : volume D ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right) (measure_closedBall_lt_top (μ:=volume) ..)).ne
    have bound := lower D mD (fun y hy => by simpa [ball,Metric.mem_closedBall,dist_zero_right] using hy.2) fin
    have weaker := bound.trans (measureReal_mono (μ:=P) (show survive ∩ endpt ⁻¹' D ⊆ survive ∩ endpt ⁻¹' B from
      inter_subset_inter_right _ (preimage_mono inter_subset_left)))
    have nn : 0≤384/heatConstant := by unfold heatConstant; positivity
    have lift := ENNReal.ofReal_le_ofReal weaker
    simp only [measureReal_def,ENNReal.ofReal_mul' nn,ENNReal.ofReal_toReal fin,
      ENNReal.ofReal_toReal (measure_ne_top P _)] at lift
    simpa only [reference,endpointLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply mB,
      Measure.map_apply me mB,Measure.restrict_apply (me mB),inter_comm (endpt ⁻¹' B) survive,
      D,mul_comm] using lift
  refine ⟨dom,Measure.le_iff.mpr fun B mB => ?_⟩
  simp only [Measure.map_apply (measurable_norm : Measurable (fun y : FiveSpace => ‖y‖)) mB]
  exact dom _

end UV.ClosedReturn
