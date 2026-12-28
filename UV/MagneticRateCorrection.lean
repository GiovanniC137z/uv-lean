import UV.MagneticRateBands

/-! Remove the scalar damping exp(−t M x) on the horizontal spectral
fibre x. The resulting Volterra equation has bounded perturbation x W.
All products keep the order of the normal heat and the insertions. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {x t T : ℝ} (m : Medium) (v : ModeSpace)

theorem contraction (u : ℝ) (v : ModeSpace) : ‖normalModeHeat u v‖≤‖v‖ :=
  ((normalModeHeat u).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _)
    (normalModeHeat_contracts _))

theorem joint_heat :
    Continuous (fun p : ℝ × ModeSpace => normalModeHeat p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hh : Tendsto (fun z : ℝ × ModeSpace => normalModeHeat z.1 p.2)
      (𝓝 p) (𝓝 (normalModeHeat p.1 p.2)) :=
    ((normalModeHeat_continuous p.2).comp continuous_fst).continuousAt
  have hz : Tendsto (fun z : ℝ × ModeSpace => ‖z.2-p.2‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℝ × ModeSpace => ‖z.2-p.2‖) by fun_prop).tendsto p
  have hd : Tendsto (fun z : ℝ × ModeSpace =>
      normalModeHeat z.1 z.2 - normalModeHeat z.1 p.2) (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    exact .of_forall fun z => by rw [←map_sub];exact contraction _ _
  simpa only [sub_add_cancel,zero_add] using hd.add hh

def correction (m : Medium) (x : ℝ) (v : ModeSpace) (n : ℕ) (t : ℝ) :=
  ((t*x)^n/(n.factorial:ℝ)) • ordered m.W n t v

def evolved (m : Medium) (x : ℝ) (v : ModeSpace) (t : ℝ) :=
  ∑' n,correction m x v n t

def convolution (A : NOp) (z : ℝ → ModeSpace) (t s : ℝ) :=
  normalModeHeat (t-s) (A (z s))

theorem correction_zero (x : ℝ) (t : ℝ) :
    correction m x v 0 t=normalModeHeat t v := by
  simp [correction,ordered]

theorem correction_start (x : ℝ) (n : ℕ) : correction m x v (n+1) 0=0 := by
  simp [correction,zero_pow (Nat.succ_ne_zero _)]

theorem correction_bound (hx : 0≤x) (n : ℕ) (ht : 0≤t) :
    ‖correction m x v n t‖ ≤ (t*x*m.K)^n/(n.factorial:ℝ)*‖v‖ := by
  have hK := m.nn
  rcases ht.eq_or_lt with he|hp
  · subst t
    cases n with
    | zero => simp [correction_zero,heat_zero]
    | succ k => rw [correction_start,norm_zero];positivity
  rw [correction,norm_smul,Real.norm_of_nonneg (by positivity :
    0≤(t*x)^n/(n.factorial:ℝ)),mul_pow (t*x)]
  have h := ((ordered m.W n t).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((ordered_bounds m.norm_le n).2 t hp) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0≤(t*x)^n/(n.factorial:ℝ))).trans_eq (by ring)

theorem correction_cont (hx : 0≤x) (n : ℕ) :
    ContinuousOn (correction m x v n) (Ici 0) := by
  cases n with
  | zero =>
    simp_rw [show correction m x v 0=(fun t => normalModeHeat t v) from
      funext (correction_zero m v x)]
    exact (normalModeHeat_continuous v).continuousOn
  | succ n =>
    intro t ht
    rcases (show 0≤t from ht).eq_or_lt with h|hp
    · subst t
      rw [ContinuousWithinAt,correction_start]
      have hc : Continuous (fun t => (t*x*m.K)^(n+1)/((n+1).factorial:ℝ)*‖v‖) := by
        fun_prop
      have hz := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ici 0))
      simp only [zero_mul,zero_pow (Nat.succ_ne_zero _),zero_div] at hz
      apply squeeze_zero_norm' _ hz
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact correction_bound m v hx _ hs
    have hc := (ordered_bounds m.norm_le (n+1)).1.continuousAt (Ioi_mem_nhds hp)
    exact ((show ContinuousAt (fun s => (s*x)^(n+1)/((n+1).factorial:ℝ)) t by
      fun_prop).smul (hc.clm_apply continuousAt_const)).continuousWithinAt

theorem correction_majorant (hx : 0≤x) (n : ℕ) (ht : t ∈ Icc 0 T) :
    ‖correction m x v n t‖ ≤ (T*x*m.K)^n/(n.factorial:ℝ)*‖v‖ := by
  have hK := m.nn
  have h0 := ht.1
  apply (correction_bound m v hx n h0).trans
  gcongr
  exact ht.2

theorem correction_sum (hx : 0≤x) (ht : 0≤t) :
    HasSum (fun n => correction m x v n t) (evolved m x v t) :=
  (Summable.of_norm_bounded ((Real.summable_pow_div_factorial (t*x*m.K)).mul_right ‖v‖)
    (fun n => correction_bound m v hx n ht)).hasSum

theorem evolved_cont (hx : 0≤x) (T : ℝ) :
    ContinuousOn (evolved m x v) (Icc 0 T) :=
  continuousOn_tsum (fun n => (correction_cont m v hx n).mono Icc_subset_Ici_self)
    ((Real.summable_pow_div_factorial (T*x*m.K)).mul_right ‖v‖)
    (fun n _ ht => correction_majorant m v hx n ht)

theorem evolved_start (x : ℝ) : evolved m x v 0=v := by
  have hh : HasSum (fun n => correction m x v n 0) (correction m x v 0 0) := by
    simpa using (finite_row (k:=0) (f:=fun n => correction m x v n 0) (by
      intro n hn
      cases n with
      | zero => exact False.elim ((lt_irrefl 0) hn)
      | succ n => exact correction_start m v x n))
  simpa [correction_zero,heat_zero] using hh.tsum_eq

theorem fibre_evolved (hx : 0≤x) (ht : 0<t) :
    fibre m x t v=exp (-(t*m.M)*x) • evolved m x v t := by
  have h := (ContinuousLinearMap.apply ℂ ModeSpace v).hasSum (fibre_sum m ht hx)
  apply h.unique
  refine ((correction_sum m v hx ht.le).const_smul (exp (-(t*m.M)*x))).congr_fun ?_
  intro n
  simp only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,poisson,
    correction,mul_smul]

end UV.HorizontalField
