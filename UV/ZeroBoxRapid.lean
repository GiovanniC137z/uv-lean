import UV.ZeroBoxTransfer

/-! A single integrable Schwartz envelope for the cell pullbacks, with no decay required from the independent transfer coordinates. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
open scoped SchwartzMap
variable {J : Type} [Fintype J]

omit [Fintype E] [DecidableEq E] in
theorem cell_envelope (ψ : 𝓢(G.Transfers × (J → V),ℂ)) :
    ∃ B : (J → V) → ℝ, Integrable B ∧ ∀ (d : ℝ),0<d → d≤1 →
      ∀ x y, ‖ψ (x,sample d ∘ y)‖ ≤ B y := by
  classical
  haveI : (volume : Measure (J → OSFourSpace)).IsAddHaarMeasure := inferInstance
  haveI : (volume : Measure (J → OSFourSpace)).HasTemperateGrowth := Measure.IsAddHaarMeasure.instHasTemperateGrowth
  let N := (volume : Measure (J → OSFourSpace)).integrablePower
  let C := 2 ^ N * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ N 0 ψ)
  have h (x : G.Transfers) (y : J → V) :
      ‖ψ (x,y)‖ ≤ C * (1+‖y‖) ^ (-(N:ℝ)) := by
    have hp : ‖y‖ ^ N * ‖ψ (x,y)‖ ≤ SchwartzMap.seminorm ℝ N 0 ψ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,y)) _)
        (norm_nonneg _)).trans (SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ N (x,y))
    simpa only [pow_zero,one_mul,zero_add] using
      (SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := N)
        (norm_nonneg y) (norm_nonneg (ψ (x,y)))
        (SchwartzMap.norm_le_seminorm ℝ ψ (x,y)) (by simpa only [zero_add] using hp))
  refine ⟨fun y => (C * 5^N) * (1 + ‖y‖) ^ (-(N : ℝ)),
    (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure (J → V))).const_mul _,?_⟩
  intro d hd hd' x y
  have hs := sample_norm y hd
  rw [norm_sub_rev] at hs
  have ht : 1+‖y‖ ≤ 5*(1+‖sample d ∘ y‖) := by
    linarith [norm_nonneg (sample d ∘ y),norm_sub_norm_le y (sample d ∘ y)]
  have hC : 0≤C := by unfold C;positivity
  refine (h x _).trans ?_
  change C * (1 + ‖sample d ∘ y‖) ^ (-(N:ℝ)) ≤ C*5^N * (1+‖y‖)^(-(N:ℝ))
  rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_natCast,Real.rpow_natCast,←div_eq_mul_inv,←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc C,←mul_pow (5:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) hC

end UV.BoxLimit