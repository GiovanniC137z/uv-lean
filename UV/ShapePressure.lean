import UV.ShapeBoxes
import UV.ChordFinishTail

/-! Free spin logarithm and physical four-volume. The sampling argument applies to a fixed, arbitrary full reciprocal basis and its dilates. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



theorem volume_relation (b c : NormalReciprocalBasis) (hd : 0<δ) (hc : ∀ i,c i=δ • b i) :
    physical b δ * cellVolume c = (2*π)^4 := by
  have he : c = b.isUnitSMul (w:=fun _ => δ) (fun _ => isUnit_iff_ne_zero.mpr hd.ne') := by
    apply DFunLike.coe_injective
    funext i
    simpa only [Module.Basis.isUnitSMul_apply] using hc i
  have eq : cellVolume c = δ^4*cellVolume b := by
    unfold cellVolume
    rw [ZSpan.measureReal_fundamentalDomain c volume b,he,Module.Basis.det_isUnitSMul]
    simp [abs_of_nonneg (by positivity : 0≤δ^4)]
  rw [eq,physical,div_mul_cancel₀ _ (mul_pos (by positivity) (cellVolume_pos _)).ne']

def constant (m σ : ℝ) := (2*exp (σ^2))/(m^2*σ^4)

theorem log_photon (hm : 0<m) (hs : 0<σ) (x : V) :
    ‖modeLog m σ x‖ ≤ constant m σ * photon (σ^2) x := by
  rw [Real.norm_of_nonneg (modeLog_nonneg ..)]
  by_cases h : x = 0
  · simp [h,modeLog,photon]
  have hx := norm_pos_iff.mpr h
  have h1 := pow_div_factorial_le_exp (σ^2*‖x‖^2) (by positivity) 2
  norm_num [Nat.factorial] at h1
  have he : exp (σ^2*‖x‖^2)*exp (-2*σ^2*‖x‖^2) ≤ exp (σ^2)*exp (-(2*σ^2*‖x‖)) := by
    rw [←exp_add,←exp_add]
    exact exp_le_exp.mpr (by nlinarith only [sq_nonneg (σ*‖x‖-σ)])
  have hlt := log_le_sub_one_of_pos
    (show 0<1+‖x‖^2/m^2*exp (-2*σ^2*‖x‖^2) by positivity)
  rw [add_sub_cancel_left] at hlt
  apply hlt.trans
  unfold constant photon
  field_simp
  rw [show -(‖x‖ * 2 * σ^2) = -(2*σ^2*‖x‖) by ring,
    show -(‖x‖^2 * 2 * σ^2) = -2*σ^2*‖x‖^2 by ring]
  linarith only [he,mul_le_mul_of_nonneg_right h1 (exp_pos (-2*σ^2*‖x‖^2)).le]

theorem log_continuous (m σ : ℝ) : Continuous (modeLog m σ) := by
  unfold modeLog
  apply Continuous.log (by fun_prop)
  intro x
  positivity

theorem log_integrable (hm : 0<m) (hs : 0<σ) : Integrable (modeLog m σ) :=
  ((continuum_soft_edge_budgets (sq_pos_of_pos hs)).1.const_mul (constant m σ)).mono'
    (log_continuous m σ).aestronglyMeasurable (Eventually.of_forall (log_photon hm hs))

def bulk (m α r : ℝ) := 2*(∫ k : V, modeLog m (sqrt (r^α)) k)/(2*π)^4

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}

theorem pressure_limit (b : NormalReciprocalBasis) (c : ι → NormalReciprocalBasis)
    (hd : Tendsto d l (𝓝[>] 0)) (hc : ∀ᶠ i in l, ∀ j,c i j=d i • b j)
    (hm : 0<m) (α : ℝ) {r : ℝ} (hr : 0<r) :
    Tendsto (fun i => powerLog (c i) m α r/physical b (d i)) l (𝓝 (bulk m α r)) := by
  let s := sqrt (r^α)
  have hs : 0<s := sqrt_pos.mpr (rpow_pos_of_pos hr _)
  have hl := expanding b c hd hc (fun _ => modeLog m s) (modeLog m s)
    (fun _ => (log_continuous m s).measurable)
    (fun x _ => ((log_continuous m s).tendsto x).comp ((sample_tendsto b x).comp hd))
    (sq_pos_of_pos hs) (C := constant m s) (by unfold constant; positivity)
    (.of_forall fun _ => log_photon hm hs)
  unfold bulk
  rw [mul_div_assoc]
  apply (hl.const_mul 2).congr
  intro i
  rw [powerLog,radialVacuumLog_eq _ hm zero_lt_one (rpow_pos_of_pos hr α),one_mul,freeLog,mul_div_assoc]

theorem normalization_lower (b : NormalReciprocalBasis) (c : ι → NormalReciprocalBasis)
    (hd : Tendsto d l (𝓝[>] 0)) (hc : ∀ᶠ i in l, ∀ j,c i j=d i • b j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {α η : ℝ} (hm : 0<m) (ha : 0<α) (he : 0<η)
    (hμ : 0 < μ.real (Icc (η/2) η))
    (hi : ∀ i, Integrable (fun r => exp (powerLog (c i) m α r)) μ) :
    ∀ y < bulk m α η, ∀ᶠ i in l,
      y < log (∫ r, exp (powerLog (c i) m α r) ∂μ)/physical b (d i) :=
  common_lower c _ ((physical_limit b).comp hd) μ hm ha he hμ hi (pressure_limit b c hd hc hm α he)

end UV.FixedShape
