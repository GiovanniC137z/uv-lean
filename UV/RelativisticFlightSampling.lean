import UV.RelativisticFlightMesh

/-! The phase samples converge under the time integral for every bounded measurable or integrable deterministic probe. No derivative of the normal path is used. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

theorem Z_joint {W:Type} [MeasurableSpace W] {v:W→Track} {u:W→ℝ}
    {p:W→S} (k:Measurable p) (a:Measurable v) (b:Measurable u):
    Measurable (fun y=>Z (p y) (u y) (v y)):=cis_ct.measurable.comp (dot_m (path_m a b) k)

theorem step_converges (hm:0<m) (h:0<T) (p:S):
    ∀ᵐ w ∂law m T,∀ᵐ t ∂slab T,Tendsto (fun n=>sample T p n w t) atTop (𝓝 (Z p t w)):=by
  rw [Measure.ae_ae_comm (measurableSet_tendsto_fun
    (fun n=>sample_m T p n measurable_fst measurable_snd)
    (Z_joint measurable_const measurable_fst measurable_snd))]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  let f:=fun n w=>Z p t w-sample T p n w t
  have a:∀ n,Measurable (f n):=fun n=>(Z_m p t).sub (sample_m T p n measurable_id measurable_const)
  have b:∀ n,(∫⁻ w,ENNReal.ofReal (‖f (n+1) w‖^2) ∂law m T)≤
      ENNReal.ofReal (2*T*‖p‖/4^n):=by
    intro n
    obtain ⟨i,hi,u⟩:=tick_cover T ht (n+1)
    have j:Integrable (fun w=>‖Z p t w-Z p (node T (n+1) i) w‖^2) (law m T):=
      (Past.square (hm:=hm) p u.1.le).int
    simp only [f,fun w=>sample_at h p w hi u]
    rw [←ofReal_integral_eq_lintegral_ofReal j (.of_forall fun _=>sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (phase_diff hm p (node_lo h _ _) u.1.le ht.2).trans ?_
    calc
      _ ≤ 2*(node T (n+1) (i+1)-node T (n+1) i)*‖p‖:=by gcongr;exact u.2
      _ = 2*T*‖p‖/4^(n+1):=by rw [tick_length];ring
      _ ≤ _ :=by gcongr <;> norm_num
  filter_upwards [geometric_ae a (by positivity) b] with w r
  have c: Tendsto (fun n=>f n w) atTop (𝓝 0):=r.tendsto_atTop_zero
  simpa [f] using (tendsto_const_nhds (x:=Z p t w)).sub c

def temporal (T:ℝ) (p:S) (f:ℝ→ℂ) (w:Track):=∫ t,f t*Z p t w ∂slab T
def approxT (T:ℝ) (p:S) (f:ℝ→ℂ) (n:ℕ) (w:Track):=∫ t,f t*sample T p n w t ∂slab T

theorem approxT_m (T:ℝ) (p:S) {f:ℝ→ℂ} (m:Measurable f) (n:ℕ):Measurable (approxT T p f n):=
  (((m.comp (measurable_snd (α:=Track))).mul
    (sample_m T p n measurable_fst measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=slab T)).measurable

theorem temporal_limit (hm:0<m) (h:0<T) (p:S) {f:ℝ→ℂ} (fi:Integrable f (slab T)):
    ∀ᵐ w ∂law m T,Tendsto (fun n=>approxT T p f n w) atTop (𝓝 (temporal T p f w)):=by
  filter_upwards [step_converges hm h p] with w a
  refine tendsto_integral_of_dominated_convergence (fun t=>‖f t‖)
    (fun n=>fi.aestronglyMeasurable.mul
      (sample_m T p n measurable_const measurable_id).aestronglyMeasurable)
    fi.norm (fun n=>?_) (a.mono fun t b=>b.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨i,hi,u⟩:=tick_cover T ht n
  rw [norm_mul,sample_at h p w hi u,Z_norm,mul_one]


end UV.Flight
