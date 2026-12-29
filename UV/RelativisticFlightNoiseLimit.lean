import UV.RelativisticFlightNoise

/-! Dominated convergence across both occupied slots and the probability space. The occupation count is unbounded on each shell. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

open Finset
variable {m T:ℝ}
def noiseBudget (C:ℝ) (x:ℕ × Track):=Config.total
  (fun e:Event=>ENNReal.ofReal ((C*‖shift e.1‖)^2)) (x.2 x.1)

theorem noiseBudget_paid (hm:0<m) (T C:ℝ):
    (∫⁻ x,noiseBudget C x ∂rows m T)≠⊤:=by
  let g:=fun e:Event=>ENNReal.ofReal ((C*‖shift e.1‖)^2)
  have a:Measurable g:=((measurable_const.mul (shift_m.comp measurable_fst).norm).pow_const
    (2:ℕ)).ennreal_ofReal
  have j:Measurable (noiseBudget C):=measurable_from_prod_countable_right
    fun s=>(Config.total_m a).comp (measurable_pi_apply s)
  have i:Integrable (fun e:Event=>(C*‖shift e.1‖)^2) (Measure.sum (bins m T)):=by
    rw [all_bins];simp_rw [mul_pow]
    exact ((shift_int hm).comp_fst ((slab T).prod visits)).const_mul _
  rw [rows,lintegral_prod _ j.aemeasurable,lintegral_count]
  change (∑' s,∫⁻ w,Config.total g (w s) ∂process (bins m T))≠⊤
  simp_rw [shell_mass (bins m T) _ a]
  rw [←lintegral_sum_measure]
  exact (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _=>sq_nonneg _)).symm.trans_ne
    ENNReal.ofReal_ne_top

theorem active_limit {u:ℕ→Slot→Track→ℂ} (hm:0<m)
    (a:∀ n j,Measurable (u n j)) {C:ℝ} (b:∀ n j w,‖u n j w‖≤C*‖jump j w‖)
    (g:∀ᵐ w ∂law m T,∀ j,Tendsto (fun n=>u n j w) atTop (𝓝 0)):
    Tendsto (fun n=>∫⁻ x,active (u n) x ∂rows m T) atTop (𝓝 0):=by
  have d (n:ℕ):active (u n)≤ᵐ[rows m T] noiseBudget C:=by
    filter_upwards with x
    exact sum_le_sum fun i _=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (b n (x.1,i) x.2) 2)
  have l:∀ᵐ x ∂rows m T,Tendsto (fun n=>active (u n) x) atTop (𝓝 0):=by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=Measure.count (α:=ℕ))
      (ν:=law m T)).ae g] with x hx
    have k (i:ℕ):Tendsto (fun n=>ENNReal.ofReal (‖u n (x.1,i) x.2‖^2)) atTop (𝓝 0):=by
      simpa using ENNReal.tendsto_ofReal ((hx (x.1,i)).norm.pow 2)
    simpa [active] using tendsto_finset_sum (range (x.2 x.1).2) (fun i _=>k i)
  simpa using tendsto_lintegral_of_dominated_convergence (f:=fun _=>0)
    (noiseBudget C) (fun n=>active_m (a n)) d (noiseBudget_paid hm T C) l


end UV.Flight
