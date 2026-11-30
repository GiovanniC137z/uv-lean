import UV.WilsonChargeVacuumOrders
import UV.WilsonChargeAveragedDerivatives

/-! Integrating charged probe responses against a square-integrable
observable of the same prepared sample. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Finset Real UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal Topology
private abbrev M := normalizedTorusVolume
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem majorant_mem_two [IsProbabilityMeasure μ] {X : Ω→Fin 4→Bool→Torus→ℝ}
    (joint : ∀ j b (n : ℕ), MemLp (fun q : Ω×Torus => |X q.1 j b q.2|^n) 2 (μ.prod M))
    {C : ℝ} (hC : 0≤C) (n : ℕ) : MemLp (fun y => responseMajorant C (X y) n) 2 μ := by
  let S (y : Ω) := markScale (fun k => C*markSize (X y) k) n
  have pos (y) : 0≤S y := add_nonneg zero_le_one (sum_nonneg (fun k _ => mul_nonneg hC (mark_size_pos _ _)))
  have mem (p : ℕ) : MemLp S p μ := (memLp_const (1:ℝ)).add
    (memLp_finset_sum (range n) (fun k _ => (mixed_spatial_budget joint (k+1) p).const_mul C))
  have ms : AEStronglyMeasurable (fun y => S y^n) μ :=
    (continuous_id.pow n).comp_aestronglyMeasurable (mem 2).aestronglyMeasurable
  have sq : Integrable (fun y => (S y^n)^2) μ := by
    simpa only [←pow_mul,Real.norm_eq_abs,abs_of_nonneg (pos _)] using (mem (n*2)).integrable_norm_pow'
  exact ((memLp_two_iff_integrable_sq ms).mpr sq).const_mul _

private theorem insert_deriv {V : ℝ→ℂ} (h : ContDiff ℝ (⊤:ℕ∞) V) (c : ℂ) (n : ℕ) (e : ℝ) :
    iteratedDeriv n (fun v => c*V v) e=c*iteratedDeriv n V e :=
  by
    induction n generalizing e with
    | zero => rfl
    | succ n ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ,show iteratedDeriv n (fun v => c*V v)=(fun v => c*iteratedDeriv n V v) from funext ih]
      exact (((h.differentiable_iteratedDeriv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)) e).hasDerivAt.const_mul c).deriv

theorem averaged_probe_orders {ι : Type*} (l : Filter ι) [l.IsCountablyGenerated]
    (N : ℝ→Ω→ℂ) (cut : ι→ℝ→Ω→ℂ)
    (meas : ∀ s e,AEStronglyMeasurable (cut s e) μ)
    (B : ℕ→Ω→ℝ) (mem : ∀ n,MemLp (B n) 2 μ)
    (paths : ∀ᵐ y ∂μ, ContDiff ℝ (⊤:ℕ∞) (fun v => N v y) ∧
      (∀ s, ContDiff ℝ (⊤:ℕ∞) (fun v => cut s v y)) ∧ ∀ n e,
      (∀ s,‖iteratedDeriv n (fun v => cut s v y) e‖≤B n y) ∧
      ‖iteratedDeriv n (fun v => N v y) e‖≤B n y ∧
      Tendsto (fun s => iteratedDeriv n (fun v => cut s v y) e) l (𝓝 (iteratedDeriv n (fun v => N v y) e)))
    [l.NeBot] (f : Ω→ℂ) (hf : MemLp f 2 μ) :
    ContDiff ℝ (⊤:ℕ∞) (fun e => ∫ y,f y*N e y ∂μ) ∧
    (∀ s,ContDiff ℝ (⊤:ℕ∞) (fun e => ∫ y,f y*cut s e y ∂μ)) ∧ ∀ (n : ℕ) (e : ℝ),
      Integrable (fun y => f y*iteratedDeriv n (fun v => N v y) e) μ ∧
      iteratedDeriv n (fun v => ∫ y,f y*N v y ∂μ) e=∫ y,f y*iteratedDeriv n (fun v => N v y) e ∂μ ∧
      Tendsto (fun s => iteratedDeriv n (fun v => ∫ y,f y*cut s v y ∂μ) e) l
        (𝓝 (iteratedDeriv n (fun v => ∫ y,f y*N v y ∂μ) e)) := by
  let D := fun n y => ‖f y‖*B n y
  have di (n) : Integrable (D n) μ := hf.norm.integrable_mul (mem n)
  have nc (e) : AEStronglyMeasurable (N e) μ :=
    aestronglyMeasurable_of_tendsto_ae (u:=l) (fun s => meas s e) (paths.mono fun y hy => (hy.2.2 0 e).2.2)
  have avg (V : ℝ→Ω→ℂ) (mv : ∀ e,AEStronglyMeasurable (V e) μ)
      (sv : ∀ᵐ y ∂μ, ContDiff ℝ (⊤:ℕ∞) (fun e => V e y))
      (bv : ∀ᵐ y ∂μ,∀ n e,‖iteratedDeriv n (fun v => V v y) e‖≤B n y) :
      ContDiff ℝ (⊤:ℕ∞) (fun e => ∫ y,f y*V e y ∂μ) ∧ ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => f y*iteratedDeriv n (fun v => V v y) e) μ ∧
        iteratedDeriv n (fun v => ∫ y,f y*V v y ∂μ) e=∫ y,f y*iteratedDeriv n (fun v => V v y) e ∂μ := by
    have weighted := fun n => bv.mono fun y hy (e : ℝ) => mul_le_mul_of_nonneg_left (hy n e) (norm_nonneg (f y))
    have iv (e) : Integrable (fun y => f y*V e y) μ := (di 0).mono' (hf.1.mul (mv e))
      ((weighted 0).mono fun y hy => by rw [norm_mul]; exact hy e)
    obtain ⟨sm,der⟩ := averaged_real_orders (fun e y => f y*V e y) iv
      (sv.mono fun y hy => contDiff_const.mul hy) (fun n => ⟨D n,di n,by
        filter_upwards [sv,weighted n] with y hy hb; intro e
        rw [insert_deriv hy,norm_mul]; exact hb e⟩)
    refine ⟨sm,fun n e => ?_⟩
    have eq := sv.mono fun y hy => insert_deriv hy (f y) n e
    exact ⟨(der n e).1.congr eq,(der n e).2.trans (integral_congr_ae eq)⟩
  have full := avg N nc (paths.mono fun _ hy => hy.1) (paths.mono fun _ hy n e => (hy.2.2 n e).2.1)
  have cuts (s) := avg (cut s) (meas s) (paths.mono fun _ hy => hy.2.1 s) (paths.mono fun _ hy n e => (hy.2.2 n e).1 s)
  refine ⟨full.1,fun s => (cuts s).1,fun n e => ⟨(full.2 n e).1,(full.2 n e).2,?_⟩⟩
  rw [(full.2 n e).2]
  apply (tendsto_integral_filter_of_dominated_convergence (D n)
    (.of_forall fun s => (((cuts s).2 n e).1).aestronglyMeasurable)
    (.of_forall fun s => paths.mono fun y hy => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hy.2.2 n e).1 s) (norm_nonneg _))
    (di n) (paths.mono fun _ hy => tendsto_const_nhds.mul (hy.2.2 n e).2.2)).congr
  exact fun s => ((cuts s).2 n e).2.symm

end UV.WilsonCharge
