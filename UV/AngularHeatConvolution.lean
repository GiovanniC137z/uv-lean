import UV.AngularPathBase

/-! Products and marked integrals of the nonnegative radial kernel. -/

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

variable {ι : Type*} (d : RadialHeatData ι)

def heat (t x y : ℝ) := ENNReal.ofReal (d.heatKernel t x y)

theorem heat_meas (t : ℝ) : Measurable (fun q : ℝ × ℝ => heat d t q.1 q.2) :=
  (d.heatKernel_measurable.comp (f:=fun q : ℝ × ℝ => (t,q))
    (measurable_const.prodMk measurable_id)).ennreal_ofReal

theorem heat_meas₂ {X : Type*} [MeasurableSpace X] (t : ℝ)
    {x y : X → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => heat d t (x z) (y z)) :=
  by simpa only [Function.comp_def] using (heat_meas d t).comp (f := fun a => (x a,y a)) (hx.prodMk hy)

theorem convolution {t u x y : ℝ} (ht : 0<t) (hu : 0<u) (hx : x∈R) (hy : y∈R) :
    (∫⁻ z, heat d t x z*heat d u z y ∂μ) = heat d (t+u) x y := by
  have ct : Continuous (d.heatKernel t x) :=
    (d.heatKernel_continuous ht).comp (f:=fun z : ℝ => (x,z)) (continuous_const.prodMk continuous_id)
  have cu : Continuous (fun z => d.heatKernel u z y) :=
    (d.heatKernel_continuous hu).comp (f:=fun z : ℝ => (z,y)) (continuous_id.prodMk continuous_const)
  have hI : Integrable (fun z => d.heatKernel t x z*d.heatKernel u z y) μ :=
    (ct.mul cu).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [heat,compose d ht hu,ofReal_integral_eq_lintegral_ofReal hI
    (ae_interval.mono fun z hz => mul_nonneg (d.heatKernel_nonnegative ht x hx z hz)
      (d.heatKernel_nonnegative hu z hz y hy))]
  exact lintegral_congr_ae (ae_interval.mono fun z hz =>
    (ENNReal.ofReal_mul (d.heatKernel_nonnegative ht x hx z hz)).symm)

def path {n : ℕ} (u : Fin (n+1) → ℝ) (x y : ℝ) (z : Fin n → ℝ) :=
  ∏ i, heat d (u i) (nodes x z y i.castSucc) (nodes x z y i.succ)

theorem path_meas {n : ℕ} (u : Fin (n+1) → ℝ) (x y : ℝ) :
    Measurable (path d u x y) :=
  Finset.measurable_prod _ fun _ _ =>
    heat_meas₂ _ _ (nodes_measurable ..) (nodes_measurable ..)

theorem path_prepend {n : ℕ} (u : Fin (n+2) → ℝ) (x y a : ℝ) (z : Fin n → ℝ) :
    path d u x y (prepend a z) = heat d (u 0) x a * path d (fun i => u i.succ) a y z := by
  simp only [path,Fin.prod_univ_succ,Fin.castSucc_zero,
    Fin.cons_zero, Fin.cons_succ,Fin.castSucc_succ,nodes,prepend,←Fin.cons_snoc_eq_snoc_cons]

theorem path_integral {n : ℕ} (u : Fin (n+1) → ℝ) (hu : ∀ i,0<u i)
    {x y : ℝ} (hx : x∈R) (hy : y∈R) :
    (∫⁻ z, path d u x y z ∂cube n) = heat d (∑ i, u i) x y := by
  induction n generalizing x with
  | zero =>
    rw [empty_integral]
    simp only [path,Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.sum_univ_succ,Fin.sum_univ_zero,mul_one,add_zero,
      nodes,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ]
    rw [show (0:Fin 1) = Fin.last 0 by rfl,Fin.snoc_last]
  | succ n ih =>
    let v : Fin (n+1) → ℝ := fun i => u i.succ
    have hv : ∀ i, 0<v i := fun i => hu i.succ
    have hs : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
    rw [prepend_integral _ (path_meas d u x y),Fin.sum_univ_succ]
    apply Eq.trans _ (convolution d (hu 0) hs hx hy)
    apply lintegral_congr_ae
    filter_upwards [ae_interval] with a ha
    simp only [path_prepend]
    rw [lintegral_const_mul _ (path_meas d v a y),ih v hv ha]

end UV.AngularWord
