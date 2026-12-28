import UV.ExchangeDepthNodes

/-! Radial time slicing with the angular charge of the full occupation. The shift times need not lie on the slicing grid. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

theorem charge_clock (hT : 0<T) {N : ℝ→ℝ} (m : Measurable N) (b : ∀ v, |N v|≤2)
    (p : RadialHistory T) :
    Tendsto (fun n => gridClock T n N (projectGrid n p)) atTop (𝓝 (ang p N)) := by
  have ct : ContinuousOn (clock p) (Icc 0 T) :=
    (p.val.continuous.continuousOn.inv₀ (fun v hv => (p.property v hv).ne')).pow 8
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ct
  unfold gridClock ang
  apply tendsto_integral_of_dominated_convergence (fun _=>4*A)
  · intro n
    have q := (cell_eval T n).comp (measurable_prodMk_left (x:=projectGrid n p))
    exact ((m.pow_const (2:ℕ)).mul (q.inv.pow_const (8:ℕ))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro v
    let i := cellIndex T n v
    have hx : ‖clock p (gridTime T n i.val)‖ ≤ A := hA _ (gridTime_mem hT n i.val
      (Nat.le_of_lt_succ i.isLt))
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    have c : N v^2 ≤ 4 := by nlinarith [sq_abs (N v),pow_le_pow_left₀ (abs_nonneg _) (b v) 2]
    exact mul_le_mul c hx (norm_nonneg _) (by norm_num)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=T))] with v hv
  have z := p.property v (Ioc_subset_Icc_self hv)
  exact (((grid_val p hT (Ioc_subset_Icc_self hv)).inv₀ z.ne').pow 8).const_mul _

def angularSlice (T : ℝ) (n : ℕ) (ℓ : ℤ) (N : ℝ→ℝ) (x : MeshVec n) :=
  exp (-((ℓ:ℝ)^2*gridClock T n N x))

theorem angle_meas (T : ℝ) (n : ℕ) (ℓ : ℤ) {N : ℝ→ℝ} (m : Measurable N) :
    Measurable (angularSlice T n ℓ N) :=
  ((measurable_const.mul (gridClock_meas T n m)).neg).exp

theorem tilt_limit (hT : 0<T) {N : ℝ→ℝ} (m : Measurable N) (b : ∀ v, |N v|≤2) (ℓ : ℤ)
    {F : RadialHistory T → ℂ} (i : Integrable F (neutralContinuousRadialLaw hT)) :
    Tendsto (fun n => ∫ p,F p*(angularSlice T n ℓ N (projectGrid n p):ℂ)
      ∂neutralContinuousRadialLaw hT) atTop
      (𝓝 (∫ p,F p*(exp (-((ℓ:ℝ)^2*ang p N)):ℂ) ∂neutralContinuousRadialLaw hT)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
  · intro n
    exact i.aestronglyMeasurable.mul ((angle_meas T n ℓ m).comp
      (proj_meas n)).complex_ofReal.aestronglyMeasurable
  · exact i.norm
  · intro n
    exact ae_of_all _ fun p => by
      rw [norm_mul,Complex.norm_real,angularSlice,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (sq_nonneg _) (gridClock_nn T n N _))))
  apply ae_of_all
  intro p
  have c : Continuous (fun x:ℝ=>F p * (exp (-((ℓ:ℝ)^2*x)):ℂ)) := by fun_prop
  exact c.continuousAt.tendsto.comp (charge_clock hT m b p)

end UV.BandExchange
