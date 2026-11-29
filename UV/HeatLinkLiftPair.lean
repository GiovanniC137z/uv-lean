import UV.HeatLinkSpinTransform
import UV.GlobalConvergence

/-! Exact spin Hilbert–Schmidt cost of a Gaussian lift, and the overlap
between distinct period lifts before averaging any real Wilson phase. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane UV.FurtherOptical
namespace UV.HeatLinkMarks

def liftSize (σ : ℝ) (z : OSFourSpace) := ‖z‖*density σ z/σ^2

theorem spin_hs_square (σ : ℝ) (z : OSFourSpace) :
    chargeInclusiveSquare (spinKernel σ z) = liftSize σ z ^ 2 := by
  let s := density σ z/(2*σ^2)
  have h : chargeInclusiveSquare ((s:ℂ) • diracSlash z) = 4*s^2*‖z‖^2 := by
    rw [chargeInclusiveSquare_eq_trace,Matrix.conjTranspose_smul,slash_adjoint,smul_mul_smul,
      diracSlash_sq,smul_smul,Matrix.trace_smul,Matrix.trace_one]
    simp only [Complex.star_def,Complex.conj_ofReal,smul_eq_mul,Fintype.card_fin]
    norm_cast
    ring
  change chargeInclusiveSquare (s • diracSlash z) = _
  rw [show s • diracSlash z = (s:ℂ) • diracSlash z by rfl,h]
  dsimp [s,liftSize]; ring

private theorem gaussian_sq_integral {a : ℝ} (ha : 0<a) :
    (∫ z : OSFourSpace, ‖z‖^2*exp (-a*‖z‖^2)) = 2*π^2*(a^3)⁻¹ := by
  have h := massless_gaussian_integral (d := 4) (by norm_num) ha
  norm_num [Gamma_add_one, Real.rpow_neg ha.le] at h
  simp only [neg_mul]
  exact h.trans (by ring)

private theorem gaussian_sq_integrable {a : ℝ} (ha : 0<a) :
    Integrable fun z : OSFourSpace => ‖z‖^2*exp (-a*‖z‖^2) := by
  have h := integrable_real_degree_gaussian (μ := (volume : Measure OSFourSpace)) (D := 2) ha (by norm_num)
  simp only [rpow_two] at h
  apply h.mono' (by fun_prop)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le),neg_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

def liftDiagonal (σ : ℝ) := (16*π^2*σ^6)⁻¹

theorem diagonal_lift {σ : ℝ} (hσ : 0<σ) :
    Integrable (fun z : OSFourSpace => liftSize σ z^2) ∧ (∫ z,liftSize σ z^2)=liftDiagonal σ := by
  let a := (2*σ^2)⁻¹
  let C := ((4*π*σ^2)^4*σ^4)⁻¹
  have ha : 0<a := by dsimp [a]; positivity
  have he : (fun z : OSFourSpace => liftSize σ z^2) = fun z => C*(‖z‖^2*exp (-a*‖z‖^2)) := by
    funext z
    rw [liftSize,density_eq,div_pow,mul_pow,div_pow,←exp_nat_mul]
    have hx : (2:ℝ)*(-‖z‖^2/(4*σ^2))= -a*‖z‖^2 := by dsimp [a]; ring
    norm_num only [Nat.cast_ofNat] at *
    rw [hx]
    dsimp [C]; ring
  rw [he]
  refine ⟨(gaussian_sq_integrable ha).const_mul _,?_⟩
  rw [integral_const_mul,gaussian_sq_integral ha]
  dsimp [C,a,liftDiagonal]; field_simp; ring

private theorem mid_norms (z w : OSFourSpace) :
    ‖z-(1/2:ℝ) • w‖^2+‖z+(1/2:ℝ) • w‖^2=2*‖z‖^2+‖w‖^2/2 := by
  have h := parallelogram_law_with_norm ℝ z ((1/2:ℝ) • w)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at h
  nlinarith only [h]

theorem distinct_lift_bound {σ : ℝ} (hσ : 0<σ) (w : OSFourSpace) :
    let F := fun z => liftSize σ (z-(1/2:ℝ) • w)*liftSize σ (z+(1/2:ℝ) • w)
    Integrable F ∧ (∫ z,F z) ≤ liftDiagonal σ*(1+‖w‖^2/(16*σ^2))*exp (-‖w‖^2/(8*σ^2)) := by
  intro F
  let a := (2*σ^2)⁻¹
  let C := ((4*π*σ^2)^4*σ^4)⁻¹ * exp (-‖w‖^2/(8*σ^2))
  have ha : 0<a := by dsimp [a]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  let H := fun z : OSFourSpace => C*(‖z‖^2*exp (-a*‖z‖^2) + (‖w‖^2/4)*wilsonHeatWindow a z)
  have hi : Integrable H := ((gaussian_sq_integrable ha).add ((wilson_heat_window_integrable ha).const_mul _)).const_mul _
  have hb (z) : F z≤H z := by
    let x := z-(1/2:ℝ) • w
    let y := z+(1/2:ℝ) • w
    have hn : ‖x‖*‖y‖≤‖z‖^2+‖w‖^2/4 := by nlinarith [sq_nonneg (‖x‖-‖y‖),mid_norms z w]
    have he : exp (-‖x‖^2/(4*σ^2))*exp (-‖y‖^2/(4*σ^2)) =
        exp (-‖w‖^2/(8*σ^2))*exp (-a*‖z‖^2) := by
      rw [←exp_add,←exp_add]; congr 1
      dsimp only [a]
      field_simp
      nlinarith only [mid_norms z w]
    let P := C*exp (-a*‖z‖^2)
    calc
      F z = (‖x‖*‖y‖)*P := by
        change liftSize σ x * liftSize σ y = (‖x‖*‖y‖)*P
        dsimp only [P,C,liftSize]; rw [density_eq,density_eq]
        rw [mul_assoc (((4*π*σ^2)^4*σ^4)⁻¹),←he]; ring
      _ ≤ (‖z‖^2+‖w‖^2/4)*P := mul_le_mul_of_nonneg_right hn (mul_nonneg hC (exp_pos _).le)
      _ = _ := by dsimp [H,P,wilsonHeatWindow]; ring
  have hF : Integrable F := hi.mono' (by dsimp [F,liftSize,density,wilsonHeatWindow]; fun_prop)
    (ae_of_all _ fun z => by
      have hp (x : OSFourSpace) : 0≤liftSize σ x := div_nonneg (mul_nonneg (norm_nonneg _) (density_pos hσ _).le) (sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (hp _) (hp _) : 0≤F z)]
      exact hb z)
  refine ⟨hF,(integral_mono hF hi hb).trans_eq ?_⟩
  dsimp only [H]
  rw [integral_const_mul,integral_add (gaussian_sq_integrable ha) ((wilson_heat_window_integrable ha).const_mul _),
    integral_const_mul,gaussian_sq_integral ha,wilson_heat_window_integral ha]
  dsimp [C,a,liftDiagonal]; field_simp; ring

end UV.HeatLinkMarks
