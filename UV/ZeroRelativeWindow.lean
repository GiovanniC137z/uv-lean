import UV.ZeroMarkedColumn
import UV.ChordFinishColumn

/-! A change of background on one transverse mode. Each lifted
chord contributes its length and no wave derivative enters the cost.
The estimate applies to every incoming momentum simultaneously. -/

noncomputable section
open MeasureTheory Real UV.HeatLinkMarks UV.BoundedHop UV.FurtherCurvatureShell
open scoped RealInnerProductSpace
namespace UV.RelativeSoft.Chord

local notation "V" => OSFourSpace

theorem phase_gap (x y : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I)‖ ≤ 2*|x-y| := by
  have h (z : ℝ) : ‖Complex.exp ((z:ℂ)*Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  rcases le_total |x-y| 1 with hx|hx
  · have he : ((x:ℂ)*Complex.I) = ((x-y:ℝ):ℂ)*Complex.I + (y:ℂ)*Complex.I := by
      push_cast
      ring
    rw [he,Complex.exp_add,← sub_one_mul,norm_mul,h,mul_one]
    have hn : ‖((x-y:ℝ):ℂ)*Complex.I‖ = |x-y| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    simpa only [hn] using Complex.norm_exp_sub_one_le (hn.trans_le hx)
  · exact (norm_sub_le ..).trans (by rw [h,h]; linarith)

variable (b c : Background) {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, ‖b.A x-c.A x‖ ≤ δ)
  (hs : b.σ = c.σ)

def asField : UV.BoundedHop.Field where
  A := b.A
  ha := b.ha.continuous
  M := b.R
  hm := zero_le_one.trans b.hr
  hb := by
    intro x
    simpa only [norm_iteratedFDeriv_zero] using b.hb 0 (by decide) x

include hb in
theorem line_gap (x z : V) : |line b.A x z-line c.A x z| ≤ δ * ‖z‖ := by
  have he : line b.A x z-line c.A x z = line (fun u => b.A u-c.A u) x z := by
    have h (d : Background) : IntervalIntegrable (fun t : ℝ => ⟪z,d.A (x+t • z)⟫) volume 0 1 := by
      have hd := d.ha.continuous
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [line,inner_sub_right,intervalIntegral.integral_sub (h b) (h c)]
  rw [he]
  exact line_size hb x z

include hδ hb hs in
theorem fourier_gap (e : ℝ) (x q : V) (i j : Fin 4) :
    ‖fourierMark 0 b.σ e b.A x q i j-fourierMark 0 c.σ e c.A x q i j‖ ≤
      2*|e| *δ*liftCost b.σ 1*(2*Gamma (5/2)/(2*b.σ)) := by
  have hi (d : Background) : Integrable (fun z => phase q z*marked 0 d.σ e d.A x z i j) :=
    UV.CellSpectrum.marked_integrable d.hs.1 (asField d) 0 e i j x q
  obtain ⟨hl,hv⟩ := relative_chord_lift_mass (wider b.hs.1)
  unfold fourierMark
  rw [←integral_sub (hi b) (hi c),←hv,←integral_const_mul]
  apply norm_integral_le_of_norm_le (hl.const_mul _)
  filter_upwards with z
  simp only [←hs,marked,pow_zero,one_mul,liftedEntry,←mul_sub,←sub_mul,norm_mul,
    phase_norm]
  have h := phase_gap (e*line b.A x z) (e*line c.A x z)
  rw [←mul_sub,abs_mul] at h
  have he : ‖chordPhase e b.A x z-chordPhase e c.A x z‖ ≤ (2*|e| *δ)*‖z‖ :=
    h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (line_gap b c hb x z)
      (abs_nonneg _)) zero_le_two).trans_eq (by ring))
  have hh : ‖spinKernel b.σ z i j‖ ≤ liftSize b.σ z := by
    rw [←spinHS_norm b.hs.1]
    exact PiLp.norm_apply_le (spinHS b.σ z) (i,j)
  have hm := lift_moment b.hs.1 1 z
  rw [pow_one] at hm
  apply (mul_le_mul he hh (norm_nonneg _) (by positivity)).trans
  rw [mul_assoc,mul_assoc (2*|e| *δ)]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

include hδ hb hs in
theorem column_gap (hd : ChordFrame) (e : ℝ) (i j : Fin 4) (k : TorusMode) :
    ‖col hd b 0 e i j k-col hd c 0 e i j k‖ ≤
      2*|e| *δ*liftCost b.σ 1*(2*Gamma (5/2)/(2*b.σ)) := by
  let M := 2*|e| *δ*liftCost b.σ 1*(2*Gamma (5/2)/(2*b.σ))
  suffices ‖col hd b 0 e i j k-col hd c 0 e i j k‖ ≤ M * ‖incoming hd k‖ by
    rwa [(incoming_unit hd).norm_eq_one,mul_one] at this
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (col hd b 0 e i j k) (col hd c 0 e i j k),
    (mem hd b 0 e i j k).coeFn_toLp,(mem hd c 0 e i j k).coeFn_toLp,
    cellMode_coe hd.basis (hd.mom k)] with x hx hx' hy' hw
  rw [hx,Pi.sub_apply,col,col,hx',hy',wave,wave,←mul_sub,norm_mul,mul_comm,incoming,hw]
  exact mul_le_mul_of_nonneg_right (fourier_gap b c hδ hb hs e x _ i j) (norm_nonneg _)

end UV.RelativeSoft.Chord