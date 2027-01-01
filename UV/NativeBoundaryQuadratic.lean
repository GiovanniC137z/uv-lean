import UV.NativeBoundaryHighModes

/-! Failure of a quadratic source coefficient after summing the normalized
positive comparison over all source frequencies. -/
noncomputable section
namespace UV.PhysicalBoundary
open MeasureTheory Real Finset Filter UV.SectorPlane
open scoped Topology InnerProductSpace

/-- Leave all modes above the cutoff at their zero-field probabilities. -/
def cutoffSignal (N : ℕ) (t : ℝ) := 1/2+∑ n∈range N,octaveExcess n t

theorem cutoff_normalized_law (N : ℕ) (t : ℝ) :
    let μ := selectedBoundaryLaw (fun n => decide (n<N)) t
    IsProbabilityMeasure μ ∧ (∫ b,boundaryCurrent b ∂μ)=cutoffSignal N t := by
  refine ⟨selected_boundary_probability _ _,?_⟩
  rw [selected_boundary_mean]
  let b := fun n => if n∈range N then octaveExcess n t else 0
  have eq (n) : octaveMass n*upperWeight (decide (n<N)) (octaveRate n*t)=octaveMass n*(1/2)+b n := by
    by_cases small : n<N <;> simp [small,b,upperWeight,octaveExcess]
    ring
  have sb : Summable b := summable_of_ne_finset_zero (s:=range N) (fun n hn => if_neg hn)
  have base := octave_total_mass.mul_right (1/2:ℝ)
  simp_rw [eq]
  rw [base.summable.tsum_add sb,base.tsum_eq,tsum_eq_sum (s:=range N) (fun n hn => show b n=0 from if_neg hn),one_mul]
  unfold cutoffSignal
  apply congrArg (fun r : ℝ => 1/2+r)
  exact sum_congr rfl fun n hn => if_pos hn

theorem cutoff_analytic (N : ℕ) (t : ℝ) : AnalyticAt ℝ (cutoffSignal N) t := by
  apply analyticAt_const.add
  apply Finset.analyticAt_fun_sum
  intro n _
  unfold octaveExcess
  fun_prop (disch := norm_num)

theorem cutoff_uniform_error (N : ℕ) (t : ℝ) :
    0≤octaveSignal true t-cutoffSignal N t ∧ octaveSignal true t-cutoffSignal N t≤(1/4:ℝ)^(N+1) := by
  have tail : octaveSignal true t-cutoffSignal N t=∑' n,octaveExcess (n+N) t := by
    rw [octave_signal_value,if_pos rfl,←(excess_summable t).sum_add_tsum_nat_add N,cutoffSignal]
    ring
  rw [tail]
  refine ⟨tsum_nonneg (fun n => (octave_excess_bounds (n+N) t).1),?_⟩
  have bd (n) : octaveExcess (n+N) t≤octaveMass n*(1/4:ℝ)^(N+1) := by
    apply (octave_excess_bounds (n+N) t).2.trans_eq
    simp only [octaveMass,pow_add,pow_one]
    ring
  have m := octave_total_mass.mul_right ((1/4:ℝ)^(N+1))
  exact (((summable_nat_add_iff N).mpr (excess_summable t)).tsum_le_tsum bd m.summable).trans_eq
    (m.tsum_eq.trans (one_mul _))

theorem cutoff_first (N : ℕ) (t : ℝ) : HasDerivAt (cutoffSignal N)
    (∑ n∈range N, octaveMass n*octaveRate n*sin (octaveRate n*t)/8) t := by
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro n _
  have hc := (hasDerivAt_cos (octaveRate n*t)).comp t ((hasDerivAt_id t).const_mul (octaveRate n))
  convert ((((hasDerivAt_const t (1:ℝ)).sub hc).const_mul (octaveMass n)).div_const 8) using 1
  dsimp; ring

theorem cutoff_second (N : ℕ) : deriv (deriv (cutoffSignal N)) 0=3*(N:ℝ)/32 := by
  have f : deriv (cutoffSignal N)=fun t => ∑ n∈range N, octaveMass n*octaveRate n*sin (octaveRate n*t)/8 :=
    funext fun t => (cutoff_first N t).deriv
  have g (n : ℕ) : HasDerivAt (fun t => octaveMass n*octaveRate n*sin (octaveRate n*t)/8) (3/32) 0 := by
    have h := (((hasDerivAt_sin (octaveRate n*0)).comp 0 ((hasDerivAt_id 0).const_mul (octaveRate n))).const_mul
      (octaveMass n*octaveRate n)).div_const 8
    convert h using 1
    simp only [mul_zero,cos_zero,one_mul,mul_one]
    nlinarith [octave_second_mass n]
  rw [f,(HasDerivAt.fun_sum (fun n (_ : n∈range N) => g n)).deriv]
  simp; ring

theorem cutoff_tends_signal (t : ℝ) : Tendsto (fun N => cutoffSignal N t) atTop (𝓝 (octaveSignal true t)) := by
  simp only [octave_signal_value,if_true,cutoffSignal]
  exact tendsto_const_nhds.add (excess_summable t).hasSum.tendsto_sum_nat

/-- The second difference quotient of each octave has a common positive
limit. The estimates hold on the punctured real line from either side. -/
theorem octave_quadratic_limit (n : ℕ) :
    Tendsto (fun t : ℝ => octaveExcess n t/t^2) (𝓝[≠] 0) (𝓝 (3/64)) := by
  simpa only [octave_second_mass,show (3/4:ℝ)/16=3/64 by norm_num] using mode_excess_limit (octaveMass n) (octaveRate n)

theorem octave_quadratic_unbounded :
    Tendsto (fun t : ℝ => (octaveSignal true t-octaveSignal true 0)/t^2) (𝓝[≠] 0) atTop := by
  have eq (t : ℝ) : octaveSignal true t-octaveSignal true 0=cosineResponse octaveMass octaveRate t := by
    simp [octave_signal_value,octaveExcess,cosineResponse,modeExcess]
  simp_rw [eq]
  apply frequency_moment_divergent octave_total_mass.summable octave_mass_nonneg
  simp only [octave_second_mass,summable_const_iff]
  norm_num

/-- A fixed squared-frequency marginal and first unit-probe response admit
both a constant source and one whose quadratic Taylor coefficient diverges. -/
theorem boundary_quadratic_obstruction (u : UnitVector Spatial) (energySq : ℝ) :
    let F := fun moving (t : ℝ) => octaveSignal moving ⟪t • u.val,u.val⟫_ℝ
    (∀ moving t, IsProbabilityMeasure (octaveBoundaryLaw moving t)) ∧
    (∀ moving t, (octaveBoundaryLaw moving t).map (fun _ : Bool => energySq)=Measure.dirac energySq) ∧
    octaveBoundaryLaw true 0=octaveBoundaryLaw false 0 ∧
    HasDerivAt (F true) 0 0 ∧ (∀ t,F false t=1/2) ∧
    Tendsto (fun t : ℝ => (F true t-F true 0)/t^2) (𝓝[≠] 0) atTop := by
  intro F
  have read (b) : F b=octaveSignal b := by
    funext t
    simp only [F,real_inner_smul_left,real_inner_self_eq_norm_sq,u.property,one_pow,mul_one]
  refine ⟨octave_probability,octave_same_band energySq,octave_zero_law,?_,?_,?_⟩
  · rw [read]; exact octave_signal_derivative_zero
  · intro t; simp [read,octave_signal_value]
  · simp only [read]; exact octave_quadratic_unbounded

end UV.PhysicalBoundary
