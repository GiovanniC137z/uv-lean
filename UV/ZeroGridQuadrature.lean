import UV.ZeroGridTrace
import UV.ZeroCellError

/-! Translation invariance upgrades a normalized summability bound of the j-th difference to a quadrature error of order d^j. All constants are independent of the photon momenta and polarization tests. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridQuadratureMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridQuadratureBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


open private unitGrid unit_volume from UV.RelativeChordConstantVolume
open UV.HeatLinkMarks.Log

theorem cell_four {y : V} (hy : y ∈ ZSpan.fundamentalDomain unitGrid) : ‖y‖ ≤ 4 := by
  have hv : ∑ i,y i • (osAxis i).val = y := by
    ext j
    change (EuclideanSpace.proj j : V →L[ℝ] ℝ) (∑ i,y i • (osAxis i).val) = _
    rw [map_sum]
    change (∑ i,(y i • (osAxis i).val) j) = y j
    simp [osAxis,EuclideanSpace.single_apply]
  calc
    _ = ‖∑ i,y i • (osAxis i).val‖ := congrArg norm hv.symm
    _ ≤ ∑ i,‖y i • (osAxis i).val‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4,(1:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,(osAxis i).property,mul_one]
      exact coordinate_small hy i
    _ = _ := by simp

theorem cell_gain {d A : ℝ} (hd : 0 < d) {f : V → ℂ} (hf : Integrable f)
    (hsum : ∀ a : V,Summable (fun k => f (boxMomentum d k+a)))
    (ha : ∀ y : V, ‖y‖ ≤ 4*d → ‖series d f y - series d f 0‖ ≤ A) :
    ‖series d f 0 - ∫ z,f z‖ ≤ A := by
  let μ := cellVolume unitGrid
  have hm : μ.real univ = 1 := by
    simpa only [μ,cellVolume,Measure.real,Measure.restrict_apply_univ] using unit_volume
  let g := fun y : V => series d f 0 - series d f (d • y)
  have he : ∀ᵐ y ∂μ, ‖g y‖ ≤ A := by
    filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet unitGrid)] with y hy
    unfold g
    rw [norm_sub_rev]
    apply ha
    rw [norm_smul,Real.norm_of_nonneg hd.le,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (cell_four hy) hd.le
  have hmeas : AEStronglyMeasurable g μ := by
    have hf' (k : TorusMode) : AEStronglyMeasurable
        (fun y => f (boxMomentum d k + d • y)) μ :=
      (((hf.comp_add_left (boxMomentum d k)).comp_smul hd.ne').aestronglyMeasurable.restrict)
    have ht : AEStronglyMeasurable (fun y => ∑' k,f (boxMomentum d k + d • y)) μ :=
      aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset TorusMode))
        (f:=fun s y => ∑ k∈s,f (boxMomentum d k+d • y))
        (fun s => (Finset.aemeasurable_fun_sum s (fun i _ => (hf' i).aemeasurable)).aestronglyMeasurable)
        (ae_of_all _ fun y => (hsum (d • y)).hasSum)
    exact aestronglyMeasurable_const.sub (ht.const_smul (d^4))
  have hg : Integrable g μ := (integrable_const _).mono' hmeas he
  have hh : Integrable (fun y => series d f (d • y)) μ := by
    simpa only [g,sub_sub_cancel,Pi.sub_def] using
      (integrable_const (series d f 0)).sub hg
  have h := norm_integral_le_of_norm_le_const he
  unfold g at h
  rw [integral_sub (integrable_const _) hh,integral_const,hm,one_smul,mul_one] at h
  rwa [←cell_average hd hf]

theorem charge_error {d : ℝ} (hd : 0<d) (hd' : d≤1) (h : Repeated true n C f) :
    ‖series d (spin f) 0 - ∫ z,spin f z‖ ≤ 8*C*(4*d)^n := by
  induction n generalizing f C with
  | zero =>
    have hs := (trace_charge hd hd' h.box 0).2
    have hi := (trace_cost h.box).2
    exact (norm_sub_le ..).trans ((add_le_add hs hi).trans_eq (by ring))
  | succ n ih =>
    apply cell_gain hd (trace_cost h.box).1 (fun a => (trace_charge hd hd' h.box a).1)
    intro y hy
    rw [←difference_charge hd hd' h.box]
    have hc := h.nn
    exact (ih (h.2 y)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hc)
      (show (0:ℝ)≤8 by norm_num)) (by positivity)).trans_eq (by ring))

variable {σ m : ℝ} {r : ℕ}

def gridLog (i : Fin r) (σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (m d : ℝ) :=
  series d (spin (polarized i σ u p m Finset.univ)) 0

theorem uniform_winding (j : ℕ) (hm : 0<m) (hσ : 0<σ) (i : Fin r) :
    ∃ A : ℝ,0≤A ∧ ∀ (d : ℝ),0<d → d≤1 →
      ∀ (u : Fin r → UnitVector K) (p : Q r),
        ‖gridLog i σ u p m d - logTrace i σ u p m‖ ≤ A*d^j ∧
        ‖gridLog i σ u p m d‖ ≤ A ∧ ‖logTrace i σ u p m‖ ≤ A := by
  obtain ⟨C,hC,H⟩ := grid_polarized j hm hσ i Finset.univ
  let A := 8*C*4^j + 4*C
  have ha : 4*C ≤ A := le_add_of_nonneg_left (by positivity)
  refine ⟨A,by unfold A; positivity,?_⟩
  intro d hd hd' u p
  have h := H u p
  refine ⟨(charge_error hd hd' h).trans ?_,((trace_charge hd hd' h.box 0).2.trans ha),
    (trace_cost h.box).2.trans ha⟩
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

end UV.ChargedGrid