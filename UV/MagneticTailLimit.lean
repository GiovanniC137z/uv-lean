import UV.MagneticTailScales

/-! Limits for the simple and derivative-of-atom weights of the
first transition. The scaled simple coefficient has a finite limit. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.MagneticTail

theorem uniform_tail {ι : Type*} {l : Filter ι} {b μ : ι → ℝ} {K : ℝ}
    (hb : Tendsto b l atTop) (hm : ∀ᶠ i in l, μ i ∈ Icc (0:ℝ) K) :
    let a := fun i => √(μ i + b i)
    let h := fun i => √(μ i + 3*b i)
    Tendsto (fun i => √(b i)*simple (b i) (a i) (h i)) l (𝓝 (simple 1 1 (√3))) ∧
    Tendsto (fun i => double (b i) (a i) (h i)/(√(b i)*deriv (threshold (b i)) (μ i)))
      l (𝓝 (4/(√3*(1+√3)))) := by
  intro a h
  have hp := hb.eventually (eventually_gt_atTop 0)
  have hu : Tendsto (fun i => μ i/b i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x:=K)).div_atTop hb)
    · filter_upwards [hp,hm] with i hi ht using div_nonneg ht.1 hi.le
    · filter_upwards [hp,hm] with i hi ht using div_le_div_of_nonneg_right ht.2 hi.le
  have ht : Tendsto (fun i => (√(μ i/b i+1),√(μ i/b i+3))) l (𝓝 (1,√3)) := by
    simpa using (((hu.add_const 1).sqrt).prodMk_nhds ((hu.add_const 3).sqrt))
  have c1 : ContinuousAt (fun z : ℝ × ℝ => simple 1 z.1 z.2) (1,√3) := by
    unfold simple
    fun_prop (disch := norm_num <;> positivity)
  have c2 : ContinuousAt (fun z : ℝ × ℝ => ratio z.1 z.2) (1,√3) := by
    unfold ratio
    fun_prop (disch := norm_num; positivity)
  constructor
  · apply (c1.tendsto.comp ht).congr'
    filter_upwards [hp,hm] with i hi hi' using (rescale hi hi'.1).1.symm
  · rw [show 4/(√3*(1+√3))=ratio 1 (√3) by simp [ratio]]
    apply (c2.tendsto.comp ht).congr'
    filter_upwards [hp,hm] with i hi hi' using (rescale hi hi'.1).2.symm

end UV.LateFinish.MagneticTail
