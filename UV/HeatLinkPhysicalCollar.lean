import UV.HeatLinkCollarDeterminant
import UV.ContinueHeatMaxwellSignSphere
import UV.CliffordContact

/-! The actual zero-field spin determinant of the heat-link symbol on
the locked Euclidean plane, and its action on the charged radial collar. -/

noncomputable section
open MeasureTheory Set Filter Real UV.ChargedBridge UV.CollarEigenmode UV.ResumeCollarSpectral
open UV.ContinueCollarHSIdentity (RadialL2 radialMeasure)
open scoped Topology Matrix
namespace UV.HeatLinkDeterminant

/-- The mass-normalized determinant on one four-spinor. The isometry
from the locked plane retains the unit longitudinal and transverse axes. -/
theorem relative_free_symbol_det {m : ℝ} (hm : 0<m) (σ : ℝ) (k : UV.SectorPlane.EuclideanPlaneMomentum) :
    ((m:ℂ)⁻¹ • freeDiracSymbol m (exp (-σ^2*‖k‖^2) • UV.HeatMaxwell.heatSectorCoordinates k)).det =
      (((1+‖k‖^2/m^2*exp (-2*σ^2*‖k‖^2))^2 : ℝ) : ℂ) := by
  rw [Matrix.det_smul,Fintype.card_fin,freeDiracSymbol_det,norm_smul,LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (exp_pos _).le,mul_pow,←exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  push_cast
  rw [show 2*(-(σ:ℂ)^2*(‖k‖:ℂ)^2) = -2*(σ:ℂ)^2*(‖k‖:ℂ)^2 by ring]
  field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
  ring

def bareWeight (b : NormalReciprocalBasis) (m κ N r : ℝ) :=
  exp (-N*log r + radialVacuumLog b m κ r)

theorem bareWeight_eq (b : NormalReciprocalBasis) {m κ r : ℝ} (hm : 0<m) (hκ : 0<κ) (hr : 0<r) (N : ℝ) :
    bareWeight b m κ N r = r^(-N)*exp (freeLog b m (sqrt (κ*r))) := by
  rw [bareWeight,exp_add,radialVacuumLog_eq b hm hκ hr,rpow_def_of_pos hr,mul_comm (-N)]

theorem bareWeight_envelopes (b : NormalReciprocalBasis) {m κ N : ℝ} (hm : 0<m) (hκ : 0<κ) (hN : 0≤N) :
    ∃ a d : ℝ, 0<a ∧ 0<d ∧ ∀ r ∈ Ioc 0 1,
      exp (d/r^2*durationLog r^3) ≤ bareWeight b m κ N r ∧ bareWeight b m κ N r ≤ exp (logWeight a r) := by
  obtain ⟨a,d,ha,hd,H⟩ := radialVacuumLog_envelopes b hm hκ
  refine ⟨a+N,d,by positivity,hd,fun r hr => ?_⟩
  obtain ⟨hl,hu⟩ := H r hr
  have hlog := log_nonpos hr.1.le hr.2
  have hz : 1≤1-log r := by linarith
  have hinv : 1 ≤ 1/r^2 := (one_le_div (sq_pos_of_pos hr.1)).mpr (pow_le_one₀ hr.1.le hr.2)
  have hW : -log r ≤ logWeight 1 r := by
    calc
      _ ≤ 1-log r := by linarith
      _ ≤ (1-log r)^3 := le_self_pow₀ hz (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hz) _) hinv
  change _ ≤ exp (-N*log r+_) ∧ exp (-N*log r+_) ≤ _
  constructor
  · apply exp_le_exp.mpr
    simp only [durationLog,abs_of_nonpos hlog,←sub_eq_add_neg]
    change logWeight d r ≤ _
    linarith only [hl,mul_nonneg hN (neg_nonneg.mpr hlog)]
  · apply exp_le_exp.mpr
    rw [show logWeight (a+N) r = logWeight a r + N*logWeight 1 r by unfold logWeight; ring]
    nlinarith only [hu,mul_le_mul_of_nonneg_left hW hN]

/-- Both short-time inequalities and the positive prepared trace at
fixed time, with the full zero-field lattice determinant as multiplier. -/
theorem physical_charged_collar (J : AngularCharge) (b : NormalReciprocalBasis)
    {m κ N : ℝ} (hm : 0<m) (hκ : 0<κ) (hN : 0≤N) :
    ∃ (B : HilbertBasis (chargedBasis J).index ℂ RadialL2) (T A : ℝ → RadialL2 →L[ℂ] RadialL2),
      (∀ i, B i = radialComplexLift ((chargedBasis J).basis i)) ∧
      (∀ t, 0<t → ∀ x i, B.repr (T t x) i = (exp (-t*(chargedBasis J).energy i):ℂ)*B.repr x i) ∧
      (∀ t, 0<t → ∀ x, ∀ᵐ r ∂radialMeasure,
        A t x r = (sqrt (bareWeight b m κ N r):ℂ)*T t x r) ∧
      (∀ t, 0<t → Summable (fun i => ‖A t (B i)‖^2)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0<t → t≤1 → log (∑' i, ‖A t (B i)‖^2) ≤ C*collarScale t) ∧
      (∃ c : ℝ, 0<c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), 0<‖A t‖^2 ∧ c*collarScale t ≤ log (‖A t‖^2)) ∧
      ∀ t, 0<t → ∀ S : RadialL2 →L[ℂ] RadialL2, S ≠ 0 → Summable (fun i => ‖S (B i)‖^2) →
        Summable (fun i => ‖A t (S (B i))‖^2) ∧ 0 < ∑' i, ‖A t (S (B i))‖^2 ∧
        (∑' i, ‖A t (S (B i))‖^2) ≤ ‖A t‖^2*(∑' i, ‖S (B i)‖^2) := by
  obtain ⟨a,d,ha,hd,h⟩ := bareWeight_envelopes b hm hκ hN
  apply charged_collar_operators J (chargedBasis J) ha hd (bareWeight b m κ N)
  · exact (Real.measurable_exp.comp ((measurable_const.mul Real.measurable_log).add (radialVacuumLog_measurable b m κ)))
  · exact fun _ => (exp_pos _).le
  · exact fun r hr => (h r hr).2
  · exact fun r hr => (h r hr).1

end UV.HeatLinkDeterminant
