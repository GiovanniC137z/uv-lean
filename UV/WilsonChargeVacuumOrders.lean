import UV.WilsonChargeTaylorBound
import UV.WilsonPhotonMarkBudget

/-! Every derivative in the electric coupling of the same compact
trace-restored vacuum weight has a polynomial, integrable majorant. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Finset Real UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal
private abbrev M := normalizedTorusVolume

def responseMajorant (C : ℝ) (X : Fin 4→Bool→Torus→ℝ) (n : ℕ) :=
  responseConstant (C*16) n * markScale (fun k => C*markSize X k) n^n

theorem majorant_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω→Fin 4→Bool→Torus→ℝ}
    (joint : ∀ j b (n : ℕ), MemLp (fun q : Ω×Torus => |X q.1 j b q.2|^n) 2 (μ.prod M))
    {C : ℝ} (hC : 0≤C) (n : ℕ) : Integrable (fun y => responseMajorant C (X y) n) μ := by
  let S (y : Ω) := markScale (fun k => C*markSize (X y) k) n
  have pos (y) : 0≤S y := add_nonneg zero_le_one (sum_nonneg (fun k _ => mul_nonneg hC (mark_size_pos _ _)))
  have mem : MemLp S n μ := (memLp_const (1:ℝ)).add
    (memLp_finset_sum (range n) (fun k _ => (mixed_spatial_budget joint (k+1) n).const_mul C))
  have sh : Integrable (fun y => S y^n) μ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pos _)] using mem.integrable_norm_pow'
  exact sh.const_mul _

variable (m w g : ℝ) (h : Fin 4→ℝ) {X : Fin 4→Bool→Torus→ℝ}
    (meas : ∀ j b,Measurable (X j b)) (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M)

def physicalSource (n : ℕ) (e : ℝ) : TraceKernel FourierSpinSlot :=
  (chargeTraceMark m w g h X n e,chargeKernelMark m w g h meas mom n e)

theorem physical_source_smooth :
    let F := physicalSource m w g h meas mom
    ContDiff ℝ (⊤:ℕ∞) (F 0) ∧ ∀ n : ℕ,iteratedDeriv n (F 0)=F n := by
  intro F
  have d (n : ℕ) (e : ℝ) : HasDerivAt (F n) (F (n+1) e) e :=
    (trace_derivative m w g h meas mom n e).prodMk (charge_kernel_derivative m w g h meas mom n e)
  have id (n : ℕ) : iteratedDeriv n (F 0)=F n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun e => (d n e).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (fun n _ => ?_),id⟩
  rw [id]; exact fun e => (d n e).differentiableAt

theorem sample_curve_cut (s : Finset TorusMode) :
    (fun v => sampleWeight s m w g h (fun j b x => phaseMark 0 v (X j b x))) =
    restoredCut (spinBox s) ∘ physicalSource m w g h meas mom 0 := by
  funext v
  change _ = _*sectionDet (matrixEntry (chargeKernelMark m w g h meas mom 0 v)) (spinBox s)
  rw [spin_det,charge_weight_entry]
  rfl

theorem all_sample_charge_orders :
    ContDiff ℝ (⊤:ℕ∞) (chargeWeight m w g h meas mom) ∧ ∀ (n : ℕ) (e : ℝ),
      Tendsto (fun s => iteratedDeriv n (fun v => sampleWeight s m w g h (fun j b x => phaseMark 0 v (X j b x))) e)
        atTop (𝓝 (iteratedDeriv n (chargeWeight m w g h meas mom) e)) := by
  have smooth := (smooth_restored_weight (physical_source_smooth m w g h meas mom).1)
  refine ⟨smooth.1,fun n e => ?_⟩
  apply (((smooth.2.2 n).tendsto_at (a:=e) (mem_univ _)).comp spin_exhaust).congr
  intro s
  exact congrArg (fun f : ℝ→ℂ => iteratedDeriv n f e) (sample_curve_cut m w g h meas mom s).symm

/-- The same majorant holds for every charged cutoff and its Fredholm
limit, with a deterministic coefficient at any given order. -/
theorem all_sample_response_bounds (m w g : ℝ) : ∃ C : ℝ, 0≤C ∧ ∀ (h : Fin 4→ℝ), (∀ j,h j∈Icc (1:ℝ) 2) →
    ∀ {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
      (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M) (n : ℕ) (e : ℝ),
    (∀ s,‖iteratedDeriv n (fun v => sampleWeight s m w g h (fun j b x => phaseMark 0 v (X j b x))) e‖≤responseMajorant C X n) ∧
      ‖iteratedDeriv n (chargeWeight m w g h meas mom) e‖≤responseMajorant C X n := by
  obtain ⟨C,hC,bound⟩ := mark_norm_budget m w g
  refine ⟨C,hC,?_⟩
  intro h hh X meas mom n e
  let f := physicalSource m w g h meas mom 0
  obtain ⟨sm,marks⟩ := physical_source_smooth m w g h meas mom
  have b (k : ℕ) : ‖iteratedDeriv k f e‖≤C*markSize X k := by
    rw [show iteratedDeriv k f=_ from marks k]; exact bound h hh meas mom k e
  have hb := real_charge_cauchy_bound sm e n b
  simp only [mark_size_zero] at hb
  refine ⟨fun s => ?_,hb.2⟩
  rw [sample_curve_cut]
  exact hb.1 _

end UV.WilsonCharge
