import UV.LocalNormalSpectrumFrame

/-! The exact spatial spectral ceiling. No truncation of the packet or the momentum measure is needed. -/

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

def ceiling (M : ℝ) (h : S → ℝ) := sSup (range (density M h))

theorem hat_bound (h : S → ℝ) (k : S) : ‖hat h k‖ ≤ ∫ x, ‖h x‖ := by
  rw [hat_eq]
  simpa only [norm_mul,osc_norm,one_mul,Complex.norm_real] using
    norm_integral_le_integral_norm (fun y => osc k (-y) * (h y:ℂ))

theorem density_bound (m : 0 < M) (h : S → ℝ) (k : S) :
    density M h k ≤ (∫ x, ‖h x‖)^2/(2*M) :=
  (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (dispersion_ge m k) zero_le_two)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hat_bound h k) 2)
        (by positivity))

theorem density_le (m : 0 < M) (h : S → ℝ) (k : S) : density M h k ≤ ceiling M h :=
  le_csSup ⟨_,forall_mem_range.mpr (density_bound m h)⟩ (mem_range_self k)

theorem ceiling_nn (m : 0 < M) (h : S → ℝ) : 0 ≤ ceiling M h :=
  (density_nn M h 0).trans (density_le m h 0)

theorem ceiling_le (m : 0 < M) (h : S → ℝ) :
    ceiling M h ≤ (∫ x, ‖h x‖)^2/(2*M) :=
  csSup_le (range_nonempty _) (forall_mem_range.mpr (density_bound m h))

def weighted (M : ℝ) (h : S → ℝ) (w : Space) (k : S) := mode M h 0 k * w k

theorem weighted_sq (M : ℝ) (h : S → ℝ) (w : Space) (k : S) :
    ‖weighted M h w k‖^2 = density M h k * ‖w k‖^2 := by
  rw [weighted,norm_mul,mul_pow,mode_sq]

theorem weighted_int (H : Packet h) (m : 0 < M) (w : Space) :
    Integrable (weighted M h w) mom := (mode_mem H m 0).integrable_mul (Lp.memLp w)

theorem weighted_L2 (H : Packet h) (m : 0 < M) (w : Space) :
    MemLp (weighted M h w) 2 mom := by
  have a := (weighted_int H m w).1
  rw [memLp_two_iff_integrable_sq_norm a]
  refine (((Lp.memLp w).integrable_norm_pow (p:=2) (by decide)).const_mul
    (ceiling M h)).mono' (a.norm.pow 2) (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),weighted_sq]
  exact mul_le_mul_of_nonneg_right (density_le m h k) (sq_nonneg _)

end UV.LocalNormal.Spectrum
