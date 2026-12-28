import UV.PairDiracRepairTails
import UV.ContinueTwoBandSpectralPulse
import UV.ContinueOrderedTorusTree

/-! The sampled scalar potential is removed by its time primitive. Keep the compensating phase at charged endpoints and a separate real angular frequency on each Coulomb line. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

def scalarWidth (ν : ℝ) : ℝ := (1+|ν|)⁻¹

theorem pulse_budget (ν t : ℝ) : |ν| * ‖hoppingPulse ν t‖ ≤ 2 := by
  by_cases hν : ν=0
  · simp [hν]
  have hn := abs_pos.mpr hν
  rw [hopping_pulse_formula hν,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_div_cancel₀ _ hn.ne']
  exact (norm_sub_le _ _).trans (by rw [opening_fourier_wave_norm,norm_one]; norm_num)

theorem pulse_decay {T t : ℝ} (ht : t ∈ Icc 0 T) (ν : ℝ) :
    ‖hoppingPulse ν t‖ ≤ (T+2)*scalarWidth ν := by
  have hf := hopping_pulse_norm ν t
  rw [abs_of_nonneg ht.1] at hf
  rw [scalarWidth,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [pulse_budget ν t,ht.2]

theorem pulse_joint : Measurable (fun z : ℝ × ℝ => hoppingPulse z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => hoppingPulse z.1 z.2) =
      fun z => if z.1=0 then (z.2:ℂ)
        else (openingFourierWave z.1 z.2-1)/(Complex.I*z.1) := by
    funext z
    split_ifs with h
    · rw [h,hopping_pulse_zero]
    exact hopping_pulse_formula h _
  rw [he]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_
  · fun_prop
  unfold openingFourierWave
  fun_prop

abbrev Kind := OrderedPhotonKind
def timeCost (b : Kind) (ν : ℝ) : ℝ :=
  match b with
  | .coulomb => scalarWidth ν
  | .transverse => 1

def markFactor (a : ℝ) (b : Kind) (ν t : ℝ) (p : K) : ℂ :=
  (exp (-(a*‖p‖)):ℂ) * match b with
    | .transverse => openingFourierWave ν t
    | .coulomb => (‖p‖:ℂ) * hoppingPulse ν t

def endCost (a : ℝ) (b : Kind) (ν : ℝ) (p : K) := exp (-(a/2*‖p‖))*timeCost b ν

theorem time_pos (b : Kind) (ν : ℝ) : 0 < timeCost b ν := by
  cases b <;> simp only [timeCost,scalarWidth] <;> positivity

theorem end_pos (a : ℝ) (b : Kind) (ν : ℝ) (p : K) : 0 < endCost a b ν p :=
  mul_pos (exp_pos _) (time_pos _ _)

theorem factor_norm {T t : ℝ} (h : t ∈ Icc 0 T) (a : ℝ) (b : Kind)
    (ν : ℝ) (p : K) :
    ‖markFactor a b ν t p‖ ≤ exp (-(a*‖p‖)) * ((1+‖p‖)*((T+2)*timeCost b ν)) := by
  have ht := h.1.trans h.2
  unfold markFactor
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  cases b with
  | transverse =>
    simp only [opening_fourier_wave_norm,timeCost,mul_one]
    nlinarith [norm_nonneg p]
  | coulomb =>
    simp only [norm_mul,Complex.norm_real,norm_norm,timeCost]
    exact mul_le_mul (by linarith) (pulse_decay h ν) (norm_nonneg _) (by positivity)

theorem factor_uniform {a T : ℝ} (ha : 0<a) (ht : 0≤T) :
    ∃ C : ℝ,0<C ∧ ∀ (b : Kind) (ν : ℝ) (p : K) (t : ℝ),t ∈ Icc 0 T →
      (1+‖p‖)*‖markFactor a b ν t p‖ ≤ C*endCost a b ν p := by
  obtain ⟨C,hC,h⟩ := temporal_loss ha 2
  refine ⟨C*(T+2),by positivity,fun b ν p t he => ?_⟩
  have hh := mul_le_mul_of_nonneg_right (h ‖p‖ (norm_nonneg _))
    (mul_nonneg (show 0≤T+2 by positivity) (time_pos b ν).le)
  refine (mul_le_mul_of_nonneg_left (factor_norm he a b ν p) (by positivity)).trans ?_
  unfold endCost
  convert hh using 1 <;> ring

theorem pulse_at {Y : Type} [MeasurableSpace Y] {u t : Y → ℝ}
    (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun y => hoppingPulse (u y) (t y)) := by
  simpa only [Function.comp_def] using pulse_joint.comp (hu.prodMk ht)

end UV.FixedShell
