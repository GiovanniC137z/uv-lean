import UV.SoftTorusPhotonLimit

/-! A derivative-free slope criterion. Refine two positive steps with the same fine mesh. The integer part leaves a remainder of size at most one mesh and the accumulated defect is quadratic. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Topology Matrix.Norms.L2Operator
namespace UV.DoubleSoft

set_option maxHeartbeats 1400000

def SlopeData (A : ℝ) (f : ℝ → ℂ) :=
  (∀ t : ℝ,0≤t → ‖f t‖≤A*t) ∧
    (∀ t s : ℝ,0≤t → 0≤s → ‖f (t+s)-f t-f s‖ ≤ A*t*s)

variable {A : ℝ} {f : ℝ → ℂ}

theorem slope_refine (ha : 0≤A) (h : SlopeData A f) {r : ℝ} (hr : 0<r)
    {x : ℝ} (hx : 0≤x) (hu : x≤r) (n : ℕ) :
    ‖f (x+n*r) - ((x+n*r : ℝ):ℂ)/r * f r‖ ≤ A*(x+n*r)^2 + 2*A*r := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hx,
      Real.norm_of_nonneg hr.le]
    have ht := mul_le_mul_of_nonneg_left (h.1 r hr.le) (div_nonneg hx hr.le)
    rw [show x/r * (A*r) = A*x by field_simp] at ht
    nlinarith [h.1 x hx, mul_le_mul_of_nonneg_left hu ha,mul_nonneg ha (sq_nonneg x)]
  | succ n ih =>
    let t := x+n*r
    have ht : 0≤t := by unfold t; positivity
    have hk : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    change ‖f (t+r)-((t+r:ℝ):ℂ)/r * f r‖ ≤ A*(t+r)^2+2*A*r
    rw [Complex.ofReal_add,add_div,div_self hk,add_mul,one_mul,
      show f (t+r) - ((t:ℂ)/r*f r+f r) =
        (f (t+r)-f t-f r) + (f t-(t:ℂ)/r*f r) by ring]
    refine (norm_add_le ..).trans ((add_le_add (h.2 t r ht hr.le) ih).trans ?_)
    change A*t*r+(A*t^2+2*A*r) ≤ _
    nlinarith [mul_nonneg ha (sq_nonneg r),mul_nonneg (mul_nonneg ha ht) hr.le]

theorem slope_estimate (ha : 0≤A) (h : SlopeData A f) {r t : ℝ} (hr : 0<r)
    (ht : 0<t) :
    ‖f t/t - f r/r‖ ≤ A*t+(2*A/t)*r := by
  let n := ⌊t/r⌋₊
  let x := t-n*r
  have hx : 0≤x := sub_nonneg.mpr ((le_div_iff₀ hr).mp (Nat.floor_le (by positivity)))
  have hu : x≤r := by
    have hn : t<((n:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    unfold x
    linarith
  have he := slope_refine ha h hr hx hu n
  rw [show x+n*r=t by simp [x]] at he
  have hk : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hj : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show f t/(t:ℂ) - f r/(r:ℂ) = (f t-(t:ℂ)/r*f r)/t by field_simp <;> ring,
    norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact (div_le_div_of_nonneg_right he ht.le).trans_eq (by field_simp <;> ring)

theorem slope_compare (ha : 0≤A) (h : SlopeData A f) {s t : ℝ} (hs : 0<s)
    (ht : 0<t) : ‖f t/t-f s/s‖ ≤ A*(t+s) := by
  have he : Tendsto (fun r : ℝ => A*t+(2*A/t)*r+(A*s+(2*A/s)*r))
      (𝓝[>] 0) (𝓝 (A*(t+s))) := by
    simpa only [mul_zero,add_zero,mul_add] using
      ((show Continuous (fun r : ℝ => A*t+(2*A/t)*r+(A*s+(2*A/s)*r)) by
        fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f r/r) _).trans
    (add_le_add (slope_estimate ha h hr ht)
      ((norm_sub_rev ..).le.trans (slope_estimate ha h hr hs)))

end UV.DoubleSoft