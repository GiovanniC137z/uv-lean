import UV.MagneticRateMild

/-! Uniqueness of the bounded-perturbation evolution and its composition
law. The iteration works on an arbitrary finite interval and makes
no smallness assumption on the horizontal spectral variable. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {A : NOp} {v : ModeSpace} {z w : ℝ → ModeSpace} {t r T : ℝ}

theorem Mild.int (h : Mild A v z) (ht : 0≤t) (r : ℝ) :
    IntervalIntegrable (convolution A z r) volume 0 t :=
  (convolution_cont (h.cont t) r).intervalIntegrable_of_Icc ht

theorem Mild.iterate (h : Mild A v z) (g : Mild A v w) {B : ℝ}
    (hb : ∀ t∈Icc 0 T,‖z t-w t‖≤B) (n : ℕ) :
    ∀ t∈Icc 0 T,‖z t-w t‖≤B*((‖A‖*t)^n/(n.factorial:ℝ)) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    intro t ht
    let C := B*‖A‖^(n+1)/(n.factorial:ℝ)
    have hn (s : ℝ) (hs : s ∈ Ioc 0 t) :
        ‖convolution A z t s-convolution A w t s‖ ≤ C*s^n := by
      rw [convolution,convolution,←map_sub,←map_sub]
      refine (contraction _ _).trans (((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le,hs.2.trans ht.2⟩) (norm_nonneg _))).trans_eq ?_)
      dsimp only [C]
      rw [mul_pow,pow_succ]
      ring
    rw [h.value t ht.1,g.value t ht.1,add_sub_add_left_eq_sub,
      ←intervalIntegral.integral_sub (h.int ht.1 t) (g.int ht.1 t)]
    apply (intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall hn)
      ((show Continuous (fun s : ℝ => C*s^n) by fun_prop).intervalIntegrable _ _)).trans_eq
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,mul_pow]
    dsimp [C]
    field_simp

theorem Mild.unique (h : Mild A v z) (g : Mild A v w) (ht : 0≤t) : z t=w t := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (f:=fun s => ‖z s-w s‖) ((h.cont t).sub (g.cont t)).norm
  have hb (s : ℝ) (hs : s∈Icc 0 t) : ‖z s-w s‖≤B :=
    hB (mem_image_of_mem _ hs)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hl := (Real.summable_pow_div_factorial (‖A‖*t)).tendsto_atTop_zero.const_mul B
  rw [mul_zero] at hl
  exact ge_of_tendsto' hl fun n => h.iterate g hb n t ⟨ht,le_rfl⟩

theorem Mild.restart (h : Mild A v z) (hr : 0≤r) :
    Mild A (z r) (fun t => z (t+r)) := by
  constructor
  · intro T
    exact (h.cont (T+r)).comp (by fun_prop : ContinuousOn (fun t => t+r) (Icc 0 T))
      (fun _ ht => ⟨add_nonneg ht.1 hr,by linarith [ht.2]⟩)
  intro t ht
  have hj : IntervalIntegrable (convolution A z (t+r)) volume r (t+r) :=
    ((convolution_cont (A:=A) (h.cont (t+r)) (t+r)).mono
      (Icc_subset_Icc hr le_rfl)).intervalIntegrable_of_Icc (le_add_of_nonneg_left ht)
  have h1 : (∫ s in (0:ℝ)..r,convolution A z (t+r) s) =
      normalModeHeat t (∫ s in (0:ℝ)..r,convolution A z r s) := by
    rw [←(normalModeHeat t).intervalIntegral_comp_comm (h.int hr r)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    simp only [convolution,add_sub_assoc,heat_add ht (sub_nonneg.mpr hs.2),
      ContinuousLinearMap.mul_apply]
  have h2 : (∫ s in (0:ℝ)..t,convolution A (fun u => z (u+r)) t s) =
      ∫ s in r..(t+r),convolution A z (t+r) s := by
    have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=t)
      (convolution A z (t+r)) r
    rw [zero_add] at he
    rw [←he]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [convolution,add_sub_add_right_eq_sub]
  rw [h.value _ (add_nonneg ht hr),←intervalIntegral.integral_add_adjacent_intervals
    (h.int hr (t+r)) hj,h1,h2,h.value r hr,map_add,heat_add ht hr,
    ContinuousLinearMap.mul_apply,add_assoc]

theorem evolved_add (m : Medium) {x : ℝ} (hx : 0≤x) (v : ModeSpace)
    (ht : 0≤t) (hr : 0≤r) :
    evolved m x v (t+r)=evolved m x (evolved m x v r) t :=
  ((evolved_mild m v hx).restart hr).unique (evolved_mild m _ hx) ht

theorem fibre_zero (m : Medium) (x : ℝ) : fibre m x 0=1 := by
  have h : HasSum (fun n => poisson m.M 0 n x • ordered m.W n 0)
      (poisson m.M 0 0 x • ordered m.W 0 0) := by
    simpa using (finite_row (k:=0) (f:=fun n => poisson m.M 0 n x • ordered m.W n 0)
      fun n hn => by simp [poisson,zero_pow hn.ne'])
  simpa [fibre,poisson,ordered,heat_zero] using h.tsum_eq

theorem fibre_add (m : Medium) {x : ℝ} (hx : 0≤x) (ht : 0≤t) (hr : 0≤r) :
    fibre m x (t+r)=fibre m x t*fibre m x r := by
  rcases ht.eq_or_lt with h|ht
  · subst t;simp [fibre_zero]
  rcases hr.eq_or_lt with h|hr
  · subst r;simp [fibre_zero]
  apply ContinuousLinearMap.ext
  intro y
  rw [ContinuousLinearMap.mul_apply,fibre_evolved m y hx hr,
    (fibre m x t).map_smul_of_tower,fibre_evolved m _ hx ht,fibre_evolved m _ hx (add_pos ht hr),
    evolved_add m hx _ ht.le hr.le,←mul_smul,←exp_add]
  rw [show -((t+r)*m.M)*x= -(r*m.M)*x+ -(t*m.M)*x by ring]

end UV.HorizontalField
