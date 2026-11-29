import UV.ContinueOrderedCurrentModes

/-! The translation character of a complete marked loop. Shifting the
origin multiplies its current by the character of the *total* supplied
four-momentum, including all signed scalar pulses and spatial links. -/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

def translate (P : OrderedTwoBandPath) (z : ℝ × Spatial) : OrderedTwoBandPath where
  hops := P.hops
  time j := P.time j + z.1
  position j := P.position j + z.2
  time_closed := congrArg (· + z.1) P.time_closed
  space_closed := congrArg (· + z.2) P.space_closed

theorem translated_step (P : OrderedTwoBandPath) (z : ℝ × Spatial) (j : ℕ) :
    (P.translate z).step j = P.step j := by simp [translate,step]

theorem translated_pulse (P : OrderedTwoBandPath) (z : ℝ × Spatial) (j : ℕ) (ω : ℝ) :
    (P.translate z).pulse j ω = Complex.exp (Complex.I*(ω:ℂ)*(z.1:ℂ)) * P.pulse j ω := by
  simp only [pulse,translate,←intervalIntegral.integral_comp_add_right,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change Complex.exp (Complex.I*(ω:ℂ)*((t + z.1 : ℝ):ℂ)) = _ * _
  rw [←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

private theorem spatial_wave_translate (p x y : Spatial) :
    spatialWave p (x+y) = spatialWave p y * spatialWave p x := by
  simp only [spatialWave,inner_add_right,←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem chart_wave_translate (ω : ℝ) (p : Spatial) (x y : ℝ × Spatial) :
    chartWave ω p (x+y) = chartWave ω p y * chartWave ω p x := by
  simp only [chartWave,Prod.fst_add,Prod.snd_add,spatial_wave_translate,Complex.ofReal_add,
    mul_add,Complex.exp_add]
  ring

theorem translated_current (P : OrderedTwoBandPath) (z : ℝ × Spatial) (m : ElectricMark) :
    m.current (P.translate z) = chartWave m.frequency m.momentum z * m.current P := by
  rcases m with ⟨ω,p,pol⟩
  cases pol with
  | density =>
    simp only [ElectricMark.current,density,translate, mul_sum]
    apply sum_congr rfl
    intro j _
    change spatialWave p (P.position j + z.2) * (P.translate z).pulse j ω = _
    rw [translated_pulse,spatial_wave_translate]
    unfold chartWave
    ring
  | spatial u =>
    simp only [ElectricMark.current,spatialCurrent,translated_step,mul_sum]
    apply sum_congr rfl
    intro j _
    have h : (P.translate z).hopWave j ω p = chartWave ω p z * P.hopWave j ω p := by
      rw [hop_chart,hop_chart,←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      rw [translated_step]
      change chartWave ω p (P.time (j+1)+z.1,P.position j+z.2+s • P.step j) = _
      rw [add_right_comm (P.position j) z.2]
      exact chart_wave_translate ω p (P.time (j+1),P.position j+s • P.step j) z
    rw [h]
    ring

private theorem chart_wave_add_transfer (t s : ℝ) (p q : Spatial) (z : ℝ × Spatial) :
    chartWave (t+s) (p+q) z = chartWave t p z * chartWave s q z := by
  unfold chartWave spatialWave
  simp only [inner_add_left,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  ring

/-- This is the basepoint factor of a vertex with any finite list of
incident modes. A zero sum of transfers removes all origin dependence. -/
theorem translated_marked_loop (P : OrderedTwoBandPath) (z : ℝ × Spatial) (xs : List ElectricMark) :
    (xs.map (fun m => m.current (P.translate z))).prod =
      chartWave (xs.map ElectricMark.frequency).sum (xs.map ElectricMark.momentum).sum z *
        (xs.map (fun m => m.current P)).prod := by
  induction xs with
  | nil => simp [chartWave,spatialWave]
  | cons m xs ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [ih,translated_current,chart_wave_add_transfer]
    ring

theorem balanced_marked_loop (P : OrderedTwoBandPath) (z : ℝ × Spatial) (xs : List ElectricMark)
    (ht : (xs.map ElectricMark.frequency).sum = 0) (hk : (xs.map ElectricMark.momentum).sum = 0) :
    (xs.map (fun m => m.current (P.translate z))).prod = (xs.map (fun m => m.current P)).prod := by
  simp [translated_marked_loop,ht,hk,chartWave,spatialWave]

end UV.SectorPlane.OrderedTwoBandPath
