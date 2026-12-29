import UV.CriticalWilsonSandwich

/-! The winding error is bounded in absolute scale. No dilation of the leading coefficient is needed, even at equality of the radial exponents. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
variable (D:ChordFrame) {σ:ℝ} (hs:0<σ) (F:UV.BoundedHop.Field) (m:ℝ)

def mainScale := boxVolume D/(16*π^2*m^2)

theorem scale_pos (hm:0<m):0<mainScale D m:=by
  unfold mainScale
  have:=box_volume_pos D
  positivity

theorem winding_bound {c:ℝ} (hc:0<c) (hs:0<σ):
    (σ^6)⁻¹ * exp (-c/σ^2) ≤ 6/c^3:=by
  have h:=Real.pow_div_factorial_le_exp (c/σ^2) (by positivity) 3
  norm_num [Nat.factorial] at h
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  field_simp at h ⊢
  linarith

theorem real_scale (hm:0<m) (a:ℝ):
    ‖(m:ℂ)⁻¹‖ₑ^2 * (volume (ZSpan.fundamentalDomain D.basis) *
      ENNReal.ofReal (liftDiagonal σ * a)) =
      ENNReal.ofReal (mainScale D m*(σ^6)⁻¹*a):=by
  have H:ENNReal.ofReal (boxVolume D)=volume (ZSpan.fundamentalDomain D.basis):=
    ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  rw [←H,←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul
    (box_volume_pos D).le,←ENNReal.ofReal_mul (sq_nonneg _),
    norm_inv,Complex.norm_real,Real.norm_of_nonneg hm.le]
  congr 1
  unfold mainScale liftDiagonal
  ring

theorem square_price (hm:0<m):
    ∃ K:ℝ, 1≤K ∧ ∀ {σ:ℝ} (hs:0<σ), σ≤1 → ∀ (F:UV.BoundedHop.Field) e,
      |‖(hop D hs F m 0 e).2‖^2 - mainScale D m * (σ^6)⁻¹| ≤ K:=by
  obtain ⟨C,c,hC,hc,H⟩:=total_sandwich D
  have h:=scale_pos D m hm
  refine ⟨1+mainScale D m * C * (6/c^3),by simp only [le_add_iff_nonneg_right];positivity,?_⟩
  intro σ hs h1 F e
  have a:=H hs h1 e F
  dsimp only at a
  have l:=mul_le_mul_left' a.1 (‖(m:ℂ)⁻¹‖ₑ^2)
  have u:=mul_le_mul_left' a.2 (‖(m:ℂ)⁻¹‖ₑ^2)
  rw [real_scale D m hm,←exact_square D hs F m e,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at l
  rw [real_scale D m hm,←exact_square D hs F m e,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at u
  have z:=mul_le_mul_of_nonneg_left (winding_bound hc hs) (mul_nonneg h.le hC)
  exact abs_le.mpr ⟨by linarith only [z,l],by linarith only [z,u]⟩


end UV.CriticalWilson
