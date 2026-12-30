import UV.LocalNormalSpectrumGram

/-! Normalize any nonzero compact smooth real packet without imposing a sign on the packet or truncating its transform. The covariance is computed before scaling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

theorem variance_positive (H : Packet h) (m : 0 < M) {x : S} (hx : h x ≠ 0) :
    0 < massive M h 0 0 := by
  rw [spectral_variance H m]
  by_contra! he
  have z := (integral_eq_zero_iff_of_nonneg (density_nn M h) (density_int m H)).mp
    (he.antisymm (integral_nonneg (density_nn M h)))
  have w : (fun k => ‖hat h k‖^2) =ᵐ[mom] (0:S → ℝ) := by
    filter_upwards [z] with k hk
    have p := dispersion_pos m k
    exact (div_eq_zero_iff.mp hk).resolve_right (by positivity)
  have pos : 0 < ∫ y, h y^2 :=
    (H.regular.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (by simp_rw [pow_two]; exact H.compact.mul_right)
      (fun y => sq_nonneg _) (x:=x) (pow_ne_zero _ hx)
  rw [←H.plancherel,integral_congr_ae w] at pos
  simp only [Pi.zero_apply,integral_zero] at pos
  exact lt_irrefl _ pos

theorem scale_covariance (c M : ℝ) (h : S → ℝ) (t : ℝ) (x : S) :
    massive M (fun y => c*h y) t x = c^2 * massive M h t x := by
  have e (s : ℝ) : smooth (fun y => c*h y) s t x = c^2 * smooth h s t x := by
    rw [smooth,smooth,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  simp only [massive,e]
  simp_rw [mul_left_comm _ (c^2), integral_const_mul]
  rw [mul_left_comm]

theorem normalized (H : Packet h) (m : 0 < M) {x : S} (hx : h x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Packet (fun y => c*h y) ∧ massive M (fun y => c*h y) 0 0 = 1 := by
  have pos := variance_positive H m hx
  let c := (√(massive M h 0 0))⁻¹
  refine ⟨c,by unfold c; positivity,⟨contDiff_const.mul H.regular,?_⟩,?_⟩
  · exact H.compact.mul_left
  rw [scale_covariance]
  unfold c
  rw [inv_pow,sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']

end UV.LocalNormal.Spectrum
