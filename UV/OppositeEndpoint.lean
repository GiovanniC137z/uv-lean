import UV.OppositeExchange

/-! For each exceptional starting mode the mixed trace has exactly the integrability of its two-scale model. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

variable (S : NormalWordSpectra)

def edge (p q : ℝ) (i j : ℤ) (w : Fin 2 → ℝ) := term S p q i j (w 0) (w 1)

theorem edge_literal (p q : ℝ) (i j : ℤ) (w : Fin 2 → ℝ) :
    edge S p q i j w =
      ∫⁻ z,radialHeatWordIntegrand S ![p,q] ![i,j] w z ∂cube 2 := by
  have h : (![w 0,w 1] : Fin 2 → ℝ)=w := by
    funext i
    fin_cases i <;> rfl
  rw [edge,term,h]

theorem edge_meas (p q : ℝ) (i j : ℤ) : Measurable (edge S p q i j) := by
  have h : edge S p q i j =
      (fun w => ∫⁻ z,radialHeatWordIntegrand S ![p,q] ![i,j] w z ∂cube 2) :=
    funext (edge_literal S p q i j)
  rw [h]
  exact (radialHeatWordIntegrand_measurable S ![p,q] ![i,j]).lintegral_prod_right

theorem edge_price (i : ℤ) (hi : i≠0) (hp : 0≤p) (hq : 0≤q) :
    ∃ d₀ : ℝ,0<d₀ ∧ ∀ d∈Ioc 0 d₀,∀ (S : NormalWordSpectra) (α β : ℝ),
      mass d (edge S p q i 0) α β < ⊤ ↔ (∫⁻ w in box 1 d,score (p+q) α β w)<⊤ := by
  obtain ⟨c,D,δ,hc,hD,hδ,H⟩ := mixed_equivalence ⟨i,hi⟩ hp hq
  refine ⟨δ/2,by positivity,fun d hd S α β => ?_⟩
  have hh (w) (hw : w∈box 1 d) :=
    H S (w 0) (w 1) (mem_box.mp hw 0).1 (mem_box.mp hw 1).1
      (by linarith [hd.2,(mem_box.mp hw 0).2,(mem_box.mp hw 1).2])
  constructor
  · intro h
    apply ENNReal.lt_top_of_mul_ne_top_right _ (ENNReal.ofReal_pos.mpr hc).ne'
    apply ne_of_lt
    rw [←lintegral_const_mul _ (score_meas _ _ _)]
    apply lt_of_le_of_lt _ h
    apply setLIntegral_mono' (box_meas _ _)
    intro w hw
    rw [score,←mul_assoc]
    exact mul_le_mul' (hh w hw).1 le_rfl
  intro h
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r:=D)) h)
  rw [←lintegral_const_mul _ (score_meas _ _ _)]
  apply setLIntegral_mono' (box_meas _ _)
  intro w hw
  rw [score,←mul_assoc]
  exact mul_le_mul' (hh w hw).2.1 le_rfl

theorem reverse_mass (p q α β d : ℝ) (i : ℤ) :
    mass d (edge S p q 0 i) α β = mass d (edge S q p i 0) β α := by
  have h : edge S p q 0 i = fun w => term S q p i 0 (w 1) (w 0) :=
    funext fun _ => term_swap ..
  rw [h,swap_mass]
  rfl

end UV.OppositeShifts
