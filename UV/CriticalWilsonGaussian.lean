import UV.CriticalWilsonCell

/-! A common integrable majorant for all marked lifts and for shifts of the input endpoint of size at most one charged width. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable {σ:ℝ} (hs:0<σ)

def shell (σ:ℝ) (z:V):=σ⁻¹*density (4*σ) z
def price (n:ℕ):ℝ:=256*(n.factorial:ℝ)*exp 4

theorem price_pos (n:ℕ) : 0<price n:=by unfold price;positivity

include hs
theorem shell_pos (z:V):0<shell σ z:=mul_pos (inv_pos.mpr hs) (density_pos (by positivity) _)

theorem shell_unit :
    (∫⁻ z,ENNReal.ofReal (shell σ z)) = ENNReal.ofReal σ⁻¹:=by
  have hd:Integrable (density (4*σ)):=by
    simpa using density_moment (show 0<4*σ by positivity) 0
  have h: (∫ z,density (4*σ) z)=1:=by
    have h:=density_transform (show 0<4*σ by positivity) 0
    simpa [phase,integral_complex_ofReal] using h
  unfold shell
  rw [←ofReal_integral_eq_lintegral_ofReal (hd.const_mul σ⁻¹)
    (ae_of_all _ fun z=>(shell_pos hs z).le),integral_const_mul,h,mul_one]

theorem widen {v z:V} (hz:‖v-z‖≤σ) (n:ℕ) :
    ‖v‖^n * density σ v ≤ price n * (σ*σ^n) * shell σ z:=by
  have hl:‖z‖≤σ+‖v‖:=by
    have h:=norm_le_norm_sub_add z v
    rw [norm_sub_rev] at h
    linarith
  have t:‖v‖/σ + -‖v‖^2/(4*σ^2) ≤ 4 + -‖z‖^2/(4*(4*σ)^2):=by
    field_simp
    nlinarith only [sq_nonneg (‖v‖-3*σ),sq_nonneg σ,sq_nonneg ‖v‖,
      pow_le_pow_left₀ (norm_nonneg _) hl 2,sq_nonneg (‖v‖-σ)]
  have a:(‖v‖/σ)^n≤(n.factorial:ℝ)*exp (‖v‖/σ):=by
    simpa only [mul_comm] using (div_le_iff₀
      (Nat.cast_pos.mpr n.factorial_pos : (0:ℝ)<n.factorial)).mp
      (Real.pow_div_factorial_le_exp (‖v‖/σ) (by positivity) n)
  have b:=(mul_le_mul_of_nonneg_right a (exp_pos (-‖v‖^2/(4*σ^2))).le)
  rw [mul_assoc,←exp_add] at b
  have h:=b.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr t) (by positivity))
  rw [div_pow,exp_add 4] at h
  rw [shell,density_eq,density_eq,price]
  field_simp at h ⊢
  linarith


end UV.CriticalWilson
