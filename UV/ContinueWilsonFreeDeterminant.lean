import UV.ContinueWilsonFreeDecay
import UV.CliffordContact

/-! Positive mode determinants and their integrated first-trace subtraction
at g=1 and zero photon coupling. -/

noncomputable section
open Real Finset
open scoped Matrix Matrix.Norms.L2Operator
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

theorem wilson_free_hop_trace (w : ℝ) (k : TorusMode) (h : Fin 4 → ℝ) :
    (wilsonFreeHop w k h).trace = -4*(w:ℂ)*∑ j,(cos ((k j:ℝ)*h j):ℂ) := by
  have hγ (j) : (euclideanGamma j).trace=0 := by
    fin_cases j <;> simp [euclideanGamma,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  simp only [wilsonFreeHop,Matrix.trace_sum,Matrix.trace_sub,Matrix.trace_smul,hγ,
    Matrix.trace_one,Fintype.card_fin,smul_eq_mul,Complex.ofReal_mul]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

theorem wilson_free_relative_det {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode) (h : Fin 4 → ℝ) :
    let p := wilsonPrincipal m w k
    let a := wilsonCosineMass m w k h
    let v := wilsonSineMomentum k h
    (1+(p:ℂ)⁻¹ • wilsonFreeHop w k h).det =
      ((((a/p)^2+(‖v‖/p)^2)^2:ℝ):ℂ) := by
  intro p a v
  have hp : 0<p := by dsimp [p,wilsonPrincipal]; positivity
  have he : 1+(p:ℂ)⁻¹ • wilsonFreeHop w k h = (p:ℂ)⁻¹ • freeDiracSymbol a v := by
    rw [←wilson_free_dirac_form,smul_add,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_smul]
  rw [he,Matrix.det_smul,Fintype.card_fin,freeDiracSymbol_det]
  push_cast
  ring

theorem wilson_free_relative_det_pos {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode) (h : Fin 4 → ℝ) :
    0 < (1+(wilsonPrincipal m w k:ℂ)⁻¹ • wilsonFreeHop w k h).det.re := by
  rw [wilson_free_relative_det hm hw,Complex.ofReal_re]
  have ha : 0<wilsonCosineMass m w k h := (mul_pos hm (sq_pos_of_pos (by positivity))).trans_le (wilson_cosine_mass_gap m hw k h)
  have hp : 0<wilsonPrincipal m w k := by unfold wilsonPrincipal; positivity
  exact sq_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos ha hp)) (sq_nonneg _))

theorem wilson_log_relative_estimate {d : ℝ} (hd : 0<d) (v : ℝ) :
    |2*log (d^2+v^2)-4*(d-1)| ≤ 4*(d-1)^2/d+2*v^2/d^2 := by
  let b := 1+v^2/d^2
  have hb : 1≤b := le_add_of_nonneg_right (by positivity)
  have hb₁ : 0<b := zero_lt_one.trans_le hb
  have hlog : log (d^2+v^2) = 2*log d+log b := by
    rw [show d^2+v^2=d^2*b by dsimp [b]; field_simp,log_mul (pow_ne_zero _ hd.ne') hb₁.ne',log_pow]
    norm_num
  have hlo := one_sub_inv_le_log_of_pos hd
  have hhi := log_le_sub_one_of_pos hd
  have hId : d-1-(1-d⁻¹)=(d-1)^2/d := by field_simp
  have hu := log_le_sub_one_of_pos hb₁
  have hl := log_nonneg hb
  have hu' : log b ≤ v^2/d^2 := by simpa only [b,add_sub_cancel_left] using hu
  have hg : d-1-log d ≤ (d-1)^2/d := by linarith only [hlo,hId]
  rw [hlog,abs_le,mul_div_assoc,mul_div_assoc]
  constructor <;> linarith only [hu',hl,hg,hhi,show 0≤v^2/d^2 by positivity,show 0≤(d-1)^2/d by positivity]

/-- Dimensionless one-mode log det₂; the linear term has the same spin
trace as in the direct displaced first trace. -/
def wilsonFreeLogRemainder (m w : ℝ) (k : TorusMode) (h : Fin 4 → ℝ) : ℝ :=
  let A := (wilsonPrincipal m w k:ℂ)⁻¹ • wilsonFreeHop w k h
  log (1+A).det.re - A.trace.re

theorem wilson_free_log_remainder_formula {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode) (h : Fin 4 → ℝ) :
    let p := wilsonPrincipal m w k
    let d := wilsonCosineMass m w k h / p
    let v := ‖wilsonSineMomentum k h‖ / p
    wilsonFreeLogRemainder m w k h = 2*log (d^2+v^2)-4*(d-1) := by
  intro p d v
  dsimp only [wilsonFreeLogRemainder]
  rw [wilson_free_relative_det hm hw,Complex.ofReal_re,log_pow,Matrix.trace_smul,wilson_free_hop_trace]
  congr 1
  · change (((p:ℂ)⁻¹ * (-4*(w:ℂ)*∑ j, (cos ((k j:ℝ)*h j):ℂ))).re) = _
    rw [show ((p:ℂ)⁻¹ * (-4*(w:ℂ)*∑ j, (cos ((k j:ℝ)*h j):ℂ))) =
        ((p⁻¹*(-4*w*∑ j,cos ((k j:ℝ)*h j)):ℝ):ℂ) by push_cast; rfl,Complex.ofReal_re]
    have hp : 0<p := by dsimp [p,wilsonPrincipal]; positivity
    dsimp only [d,wilsonCosineMass]
    change _ = 4*((p-w*∑ j,cos ((k j:ℝ)*h j))/p-1)
    field_simp
    ring

end UV
