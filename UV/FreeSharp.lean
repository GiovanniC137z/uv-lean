import UV.FreeClock

/-! Combine the finite clock offset with the positive ground-mode ratio. This strengthens two-sided comparison to a ratio limit. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def clock (C r : ℝ) := ∫ s in r..(1/2), (best C s)⁻¹
def model (C q r : ℝ) := r^4*exp (-(2*q/(3*c₀ C))/r^3)

theorem clock_offset (H : normal C) :
    Tendsto (fun r => clock C r-leading C r) (𝓝[>] 0) (𝓝 (offset C)) := by
  have ha : (0:ℝ)<1/2 := by norm_num
  have hi : IntegrableOn (shift C) (uIcc (0:ℝ) (1/2)) := by
    rw [uIcc_of_le ha.le]
    exact (shift_int H).mono_set (Icc_subset_Icc le_rfl (by norm_num))
  have hh := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le ha.le] at hh
  have hh' : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 (1/2)] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT ha))
  refine (((hh 0 ⟨le_rfl,ha.le⟩).tendsto.mono_left hh').sub_const (leading C (1/2))).congr' ?_
  filter_upwards [inside,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with r hr hk
  have hle : r≤1/2 := le_of_lt hk
  obtain ⟨hk',he⟩ := leading_integral H hr.1 hle
  have hs : uIcc r (1/2) ⊆ Ioc (0:ℝ) 1 := by
    rw [uIcc_of_le hle]
    exact fun _ hx => sub hr.1 (by norm_num) hx
  have hf : IntervalIntegrable (fun s => (best C s)⁻¹) volume r (1/2) :=
    intervalIntegral.intervalIntegrable_inv (fun _ h => (best_pos H (hs h)).ne')
      ((best_cont H).mono (hs.trans Ioc_subset_Icc_self))
  unfold shift clock
  rw [intervalIntegral.integral_sub hf hk',he]
  ring

theorem sharp_ratio (H : normal C) {ψ : ℝ → ℝ} {q L : ℝ} (hl : 0<L)
    (ht : Tendsto (fun r => best C r*ψ r^2/(best C r*exp (-2*q*clock C r)))
      (𝓝[>] 0) (𝓝 L)) :
    ∃ K : ℝ,0<K ∧ Tendsto (fun r => best C r*ψ r^2 / model C q r) (𝓝[>] 0) (𝓝 K) := by
  have hc := c_pos H
  refine ⟨L*(√C/56)*exp (-2*q*offset C),
    mul_pos (mul_pos hl hc) (exp_pos _),?_⟩
  refine ((ht.mul (best_tip H)).mul (((clock_offset H).const_mul (-2*q)).rexp)).congr' ?_
  filter_upwards [inside] with r hr
  have hp := best_pos H hr
  have hd := hr.1
  have he : -2*q*(clock C r-leading C r)= -2*q*clock C r- -(2*q/(3*c₀ C))/r^3 := by
    unfold leading
    field_simp
    ring
  simp only [he,exp_sub,model]
  field_simp

theorem comparison {q K : ℝ} {f : ℝ → ℝ} (hk : 0<K)
    (ht : Tendsto (fun r => f r / model C q r) (𝓝[>] 0) (𝓝 K)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),K/2*model C q r ≤ f r ∧ f r ≤ 2*K*model C q r := by
  filter_upwards [inside,ht.eventually (Icc_mem_nhds (half_lt_self hk)
    (show K<2*K by linarith))] with r hr he
  have hp : 0<model C q r := by have := hr.1;unfold model;positivity
  exact ⟨(le_div_iff₀ hp).mp he.1,(div_le_iff₀ hp).mp he.2⟩

end UV.FreeSlope
