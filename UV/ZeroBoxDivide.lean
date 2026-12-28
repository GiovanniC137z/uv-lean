import UV.ZeroBoxFactors

/-! Off the mesh a bounded extension simplifies domination. On every physical lattice point the extension cancels exactly against the measured photon product. At a zero spatial mode the bare photon already vanishes. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable {v a δ : ℝ} (g : GradedGaugeCutoff v) (L : E → CTPhoton)
  (hv : 0<v) (ha : 0<a)

def pay (n : ℕ) (d w : ℝ) (f : ℂ) := f / (max (d^n) w : ℝ)

theorem pay_limit {n : ℕ} (hn : n≠0) {d w : ℕ → ℝ} {f : ℕ → ℂ} {a : ℝ} {z : ℂ}
    (hd : Tendsto d atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 a))
    (ha : 0<a) (hf : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun i => pay n (d i) (w i) (f i)) atTop (𝓝 (z/a)) := by
  have ht := (hd.pow n).max hw
  rw [zero_pow hn,max_eq_right ha.le] at ht
  exact hf.div ht.ofReal (Complex.ofReal_ne_zero.mpr ha.ne')

theorem pay_bound {n : ℕ} {d w A C : ℝ} {z z' : ℂ}
    (hd : 0<d) (hd' : d≤1) (hA : 0≤A) (hC : 0≤C)
    (hz : ‖z‖≤A*w) (he : ‖z'-z‖≤C*d^(n+1)) :
    ‖pay n d w z'‖ ≤ A+C := by
  have hm : 0<max (d^n) w := (pow_pos hd n).trans_le (le_max_left _ _)
  rw [pay,norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le,div_le_iff₀ hm,add_mul]
  have hsum : ‖z'‖≤‖z‖+‖z'-z‖ := by linarith [norm_sub_norm_le z' z]
  refine hsum.trans (add_le_add
    (hz.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hA))
    (he.trans (mul_le_mul_of_nonneg_left ?_ hC)))
  rw [pow_succ]
  exact (mul_le_of_le_one_right (by positivity) hd').trans (le_max_left _ _)

theorem pay_meas {X : Type*} [MeasurableSpace X] {n : ℕ} {d : ℝ}
    {w : X → ℝ} {F : X → ℂ} (hw : Measurable w) (hf : Measurable F) :
    Measurable (fun x => pay n d (w x) (F x)) :=
  hf.div (Complex.continuous_ofReal.measurable.comp (measurable_const.max hw))

omit [DecidableEq E] in
theorem paid_grid {d : ℝ} (hd : 0<d) (hd' : d≤1) {q : E → V}
    (h : ∀ i,Grid d (point (q i))) (z : ℂ) :
    pay (2*Fintype.card E+1) d (gains G L q) z * (G.combined g a L q : ℂ) =
      z * (direct G g L a q : ℂ) := by
  rw [combined_eq,Complex.ofReal_mul]
  by_cases hn : ∀ i,point (q i)≠0
  · have hw := gains_pos G L hn
    have hh : d^(2*Fintype.card E+1)≤gains G L q := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (by positivity) hd').trans (gains_grid G L hd hd' h hn)
    rw [pay,max_eq_right hh,←mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw.ne')]
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  rw [direct_zero G g L q i hi,Complex.ofReal_zero,mul_zero,mul_zero,mul_zero]

omit [DecidableEq E] in
theorem paid_continuum {q : E → V} (h : ∀ i,point (q i)≠0) (z : ℂ) :
    z/(gains G L q:ℂ) * (G.combined g a L q : ℂ) = z * (direct G g L a q : ℂ) := by
  rw [combined_eq,Complex.ofReal_mul,←mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (gains_pos G L h).ne')]

end UV.BoxLimit