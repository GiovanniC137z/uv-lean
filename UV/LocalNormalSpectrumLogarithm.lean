import UV.LocalNormalSpectrumCompact

/-! Summability and volume bound for the real Gaussian logarithm. A single choice of ε works for every spatial cube, even if the covariance has a null space. -/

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

def price (ε z : ℝ) := -(1/2:ℝ)*log (1-2*ε*z)

theorem price_bound {ε z : ℝ} (a : 0 ≤ ε) (p : 0 ≤ z) (b : 4*ε*z ≤ 1) :
    0 ≤ price ε z ∧ price ε z ≤ 2*ε*z := by
  have g : 0 ≤ 2*ε*z := by positivity
  have e : 0 < 1-2*ε*z := by linarith
  have u : (1-2*ε*z)⁻¹ ≤ 1+4*ε*z := by
    rw [inv_le_iff_one_le_mul₀ e]
    nlinarith [mul_nonneg g (sub_nonneg.mpr b)]
  unfold price
  constructor
  · exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos e.le (by linarith))
  linarith [Real.one_sub_inv_le_log_of_pos e]

theorem total_price {J : Type} {w : J → ℝ} {V L ε : ℝ} (s : HasSum w V)
    (b : ∀ j, w j ∈ Icc 0 L) (a : 0 ≤ ε) (l : 4*ε*L ≤ 1) :
    Summable (fun j => price ε (w j)) ∧
    (∑' j, price ε (w j)) ∈ Icc 0 (2*ε*V) := by
  have d (j : J) := price_bound a (b j).1
    ((mul_le_mul_of_nonneg_left (b j).2 (by positivity : 0 ≤ 4*ε)).trans l)
  have r := s.mul_left (2*ε)
  have k : Summable (fun j => price ε (w j)) :=
    Summable.of_nonneg_of_le (fun j => (d j).1) (fun j => (d j).2) r.summable
  exact ⟨k,tsum_nonneg fun j => (d j).1,
    hasSum_le (fun j => (d j).2) k.hasSum r⟩

def strength (M : ℝ) (h : S → ℝ) := (4*(1+ceiling M h))⁻¹

theorem strength_pos (m : 0 < M) (h : S → ℝ) : 0 < strength M h := by
  have := ceiling_nn m h
  unfold strength
  positivity

theorem strength_small (m : 0 < M) (h : S → ℝ) : 4*strength M h*ceiling M h ≤ 1 := by
  have := ceiling_nn m h
  rw [strength,mul_comm 4,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  linarith

end UV.LocalNormal.Spectrum
