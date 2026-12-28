import UV.MagneticRateCorrection

/-! The insertion series solves the actual vector-valued Duhamel equation
on every finite interval. In particular it is determined by the normal
heat generator and the given rate, independently of a path law. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) (v : ModeSpace) {x t T : ℝ}

def kick (m : Medium) (x : ℝ) : NOp := x • m.W

theorem heat_apply_cont {τ : ℝ → ℝ} {z : ℝ → ModeSpace} {s : Set ℝ}
    (ht : ContinuousOn τ s) (hz : ContinuousOn z s) :
    ContinuousOn (fun r => normalModeHeat (τ r) (z r)) s := by
  intro y hy
  have he := ((normalModeHeat_continuous (z y)).continuousAt
    (x:=τ y)).tendsto.comp (ht y hy).tendsto
  have hn := ((hz y hy).tendsto.sub_const (z y)).norm
  rw [sub_self,norm_zero] at hn
  have hd : Tendsto (fun r => normalModeHeat (τ r) (z r) - normalModeHeat (τ r) (z y))
      (𝓝[s] y) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hn
    exact .of_forall fun _ => by rw [←map_sub];exact contraction _ _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add he

theorem convolution_cont {A : NOp} {z : ℝ → ModeSpace} {s : Set ℝ}
    (hc : ContinuousOn z s) (t : ℝ) : ContinuousOn (convolution A z t) s :=
  by
    unfold convolution
    exact heat_apply_cont (τ:=fun r => t-r) (z:=fun r => A (z r))
      (by fun_prop) (A.continuous.comp_continuousOn hc)

theorem correction_succ (x : ℝ) (ht : 0<t) (n : ℕ) :
    correction m x v (n+1) t = ∫ s in (0:ℝ)..t,
      convolution (kick m x) (correction m x v n) t s := by
  let F := convolution (kick m x) (correction m x v n) t
  have he : t • (∫ u,F (t*u) ∂unitTime) = ∫ s in (0:ℝ)..t,F s := by
    rw [unitTime,setIntegral_congr_set Ioo_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.smul_integral_comp_mul_left,
      mul_zero,mul_one]
  rw [←he,correction,ordered,ContinuousLinearMap.integral_apply (insert_int m.W n ht),
    ←integral_smul,←integral_smul]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [F,convolution,kick,correction,insert,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,(normalModeHeat _).map_smul_of_tower,m.W.map_smul_of_tower,←mul_smul]
  congr 1
  rw [density,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ,mul_pow,mul_pow]
  field_simp
  ring

theorem convolution_majorant (hx : 0≤x) (_ht : 0<t) (n : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 t) :
    ‖convolution (kick m x) (correction m x v n) t s‖ ≤
      ‖kick m x‖ * ((t*x*m.K)^n/(n.factorial:ℝ)*‖v‖) :=
  (contraction _ _).trans (((kick m x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (correction_majorant m v hx n ⟨hs.1.le,hs.2⟩) (norm_nonneg _)))

theorem convolution_sum (hx : 0≤x) (ht : 0<t) :
    HasSum (fun n => correction m x v (n+1) t)
      (∫ s in (0:ℝ)..t,convolution (kick m x) (evolved m x v) t s) := by
  simp_rw [correction_succ m v x ht,intervalIntegral.integral_of_le ht.le]
  have hs := ((Real.summable_pow_div_factorial (t*x*m.K)).mul_right ‖v‖).mul_left ‖kick m x‖
  apply hasSum_integral_of_dominated_convergence
    (fun n _ => ‖kick m x‖*((t*x*m.K)^n/(n.factorial:ℝ)*‖v‖))
  · intro n
    exact (convolution_cont (A:=kick m x) ((correction_cont m v hx n).mono
      (show Ioc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1.le)) t).aestronglyMeasurable
        measurableSet_Ioc
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=t))]
      with s hs'
    exact convolution_majorant m v hx ht n hs'
  · exact .of_forall fun _ => hs
  · exact integrable_const _
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=t))]
    with s hs'
  exact ((correction_sum m v hx hs'.1.le).mapL (kick m x)).mapL (normalModeHeat (t-s))

structure Mild (A : NOp) (v : ModeSpace) (z : ℝ → ModeSpace) : Prop where
  cont : ∀ T,ContinuousOn z (Icc 0 T)
  value : ∀ t,0≤t → z t=normalModeHeat t v+∫ s in (0:ℝ)..t,convolution A z t s

theorem evolved_mild (hx : 0≤x) : Mild (kick m x) v (evolved m x v) := by
  refine ⟨evolved_cont m v hx,?_⟩
  intro t ht
  rcases ht.eq_or_lt with he|hp
  · subst t
    simp [evolved_start,heat_zero]
  rw [evolved,(correction_sum m v hx ht).summable.tsum_eq_zero_add,correction_zero,
    (convolution_sum m v hx hp).tsum_eq]

end UV.HorizontalField
