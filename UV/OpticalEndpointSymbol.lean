import UV.OpticalEndpointThermal
import UV.OpticalEndpointKernel

/-! The actual scalar or first-derivative hop. A unit complex phase may depend on the whole time history. The square pays precisely the split-end power. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open private UV.OpticalPairVolume.scaled_envelope from UV.OpticalVolumeFull

namespace Model
variable (M : Model)

theorem symbol_bound :
    ∃ L : ℝ,0≤L ∧ ∀ r>0,∀ x : Spatial, |M.symbol r x|≤L*M.envelope r x := by
  obtain ⟨D,hD,b⟩:=UV.OpticalPairVolume.scaled_envelope M.hk M.E.b
  refine ⟨|M.g| * D,mul_nonneg (abs_nonneg _) hD,?_⟩
  intro r hr x
  have h:=M.pulse_pos hr
  have g:=b (M.pulse r*‖x‖) (mul_nonneg h.le (norm_nonneg _))
  have E : (M.pulse r)⁻¹^M.E.b*(M.pulse r*‖x‖)^M.E.b = ‖x‖^M.E.b := by
    rw [←mul_pow,inv_mul_cancel_left₀ h.ne']
  have J:=mul_le_mul_of_nonneg_left g (mul_nonneg (abs_nonneg M.g) (M.loss_nn r))
  rw [show -(M.κ*(M.pulse r*‖x‖)^2)= -(M.κ*M.pulse r^2)*‖x‖^2 by ring,
    show -(M.κ/2*(M.pulse r*‖x‖)^2)= -(M.κ/2*M.pulse r^2)*‖x‖^2 by ring] at J
  unfold symbol
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),abs_of_pos (exp_pos _)]
  unfold envelope heat loss
  unfold loss at J
  rw [←mul_assoc, mul_assoc |M.g|, E] at J
  exact J.trans_eq (by ring)

theorem pulse_cont : Continuous M.pulse :=
  continuous_abs.rpow_const (p:=M.E.α/2) fun _ => Or.inr (half_pos M.E.ha).le
theorem symbol_cont : Continuous (fun q : ℝ × Spatial=>M.symbol q.1 q.2) := by
  unfold symbol
  have h:=M.pulse_cont
  fun_prop

def drive (p : M.Path) (x : Spatial) (φ : ℝ→ℂ) (t : ℝ) : ℂ :=
  (M.symbol (p.val t) x:ℂ)*φ t

theorem drive_c (p : M.Path) (x : Spatial) {φ : ℝ→ℂ} (u : Continuous φ) :
    Continuous (M.drive p x φ) :=
  (Complex.continuous_ofReal.comp (M.symbol_cont.comp
    (p.val.continuous.prodMk continuous_const))).mul u

theorem drive_norm (p : M.Path) (x : Spatial) {φ : ℝ→ℂ} (u : ∀ t,‖φ t‖=1) (t : ℝ) :
    ‖M.drive p x φ t‖ = |M.symbol (p.val t) x| := by
  rw [drive,norm_mul,u,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem inside_point {p : M.Path} (hp : M.inside p) {t : ℝ} (h : t∈Icc (0:ℝ) M.T) :
    p.val t∈Ioc (0:ℝ) 1 := ⟨p.property t h,hp t h⟩

theorem accumulated :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ x : Spatial,∀ φ : ℝ→ℂ,Continuous φ →
      (∀ t,‖φ t‖=1) → Flow.accum (M.drive p x φ) M.T ≤ C*M.B p := by
  obtain ⟨L,_,q⟩:=M.symbol_bound
  refine ⟨L^2,sq_nonneg _,?_⟩
  intro p hp x φ u v
  have c:=M.drive_c p x u
  unfold Flow.accum B occupy neutralRadialOccupation
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on M.ht.le ((c.norm.pow 2).intervalIntegrable _ _)
    (((sampled_cont M.E.cost p).intervalIntegrable_of_Icc M.ht.le).const_mul _)
  intro t ht
  have r:=M.inside_point hp ht
  rw [M.drive_norm p x v]
  refine (pow_le_pow_left₀ (abs_nonneg _) (q _ r.1 x) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (M.envelope_nn _ _)
    (M.local_bound _ _) 2).trans (M.loss_square r)) (sq_nonneg _)

end Model

end UV.OpticalMoment
