import UV.AngularTraceMode

/-! A cut at a radial vertex separates the product measure. The endpoints
can coincide, since all identities below are pointwise on the interval. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

abbrev cube (n : ℕ) := Measure.pi (fun _ : Fin n => radialMeasure)

def prepend {n : ℕ} (x : ℝ) (z : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons x z

theorem prepend_eq {n : ℕ} (x : ℝ) (z : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm (x,z) = prepend x z := by
  change (0:Fin (n+1)).insertNth (α:=fun _ => ℝ) x z = _
  simp [prepend]

theorem prepend_integral {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂cube (n+1)) = ∫⁻ x, ∫⁻ y, f (prepend x y) ∂cube n ∂μ := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e (radialMeasure.prod (cube n)) (cube (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [←he.lintegral_comp_emb e.measurableEmbedding f,lintegral_prod (fun q => f (e q)) (hf.comp e.measurable).aemeasurable]
  simp only [e,prepend_eq]

theorem empty_integral (f : (Fin 0 → ℝ) → ℝ≥0∞) : (∫⁻ z,f z ∂cube 0) = f 0 := by
  have h : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
  rw [h,lintegral_const]
  simp [cube]

def nodes {n : ℕ} (x : ℝ) (z : Fin n → ℝ) (y : ℝ) : Fin (n+2) → ℝ :=
  Fin.cons x (Fin.snoc z y)

theorem nodes_prepend {n : ℕ} (x a : ℝ) (z : Fin n → ℝ) (y : ℝ) :
    nodes x (prepend a z) y = Fin.cons x (nodes a z y) := by
  unfold nodes prepend
  rw [←Fin.cons_snoc_eq_snoc_cons]

theorem nodes_measurable {n : ℕ} (x y : ℝ) (i : Fin (n+2)) :
    Measurable (fun z : Fin n → ℝ => nodes x z y i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [nodes,Fin.cons_zero];exact measurable_const
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [nodes,Fin.cons_succ,Fin.snoc_last];exact measurable_const
  simp only [nodes,Fin.cons_succ,Fin.snoc_castSucc]
  exact measurable_pi_apply k

theorem loop_step {n : ℕ} (x : ℝ) (z : Fin n → ℝ) (i : Fin (n+1)) :
    nodes x z x i.castSucc = prepend x z i ∧ nodes x z x i.succ = prepend x z (i+1) := by
  have h : nodes x z x = Fin.snoc (prepend x z) x := Fin.cons_snoc_eq_snoc_cons x z x
  rw [h,Fin.snoc_castSucc]
  refine ⟨rfl,?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show (Fin.last n).succ = Fin.last (n+1) by rfl, Fin.snoc_last]
    have he : Fin.last n + 1 = (0 : Fin (n+1)) := by apply Fin.ext; simp
    rw [he,prepend,Fin.cons_zero]
  rw [←Fin.castSucc_succ,Fin.snoc_castSucc]
  apply congrArg (prepend x z)
  simp

theorem ae_cube (n : ℕ) : ∀ᵐ z ∂cube n, ∀ i, z i ∈ R := by
  rw [cube,radialMeasure_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
    with z hz
  exact fun i => Ioo_subset_Ioc_self (hz i (mem_univ i))

theorem ae_interval : ∀ᵐ x ∂radialMeasure, x∈R := ae_restrict_mem measurableSet_Ioc

end UV.AngularWord
