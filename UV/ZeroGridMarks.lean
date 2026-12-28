import UV.ZeroGridAverage
import UV.HeatLinkInternalWeights

/-! The same heat-link mark controls every transfer on the reciprocal lattice. Its higher charged differences are averages with additional unit-vector insertions. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridMarksMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridMarksBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


open private mark_cap from UV.HeatLinkMixedMark
variable {σ : ℝ}

theorem box_mark (hσ : 0<σ) (l : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ u : Fin (l+1) → UnitVector K, Box true C (mark σ u) := by
  obtain ⟨B,hB,H⟩ := shifted_sum
  obtain ⟨P,hP,G⟩ := mark_cap hσ l
  obtain ⟨L,hL,F⟩ := charged_contact_moment_all_widths l 6
  let A := L*σ^l*((min σ 1)^6)⁻¹
  have hA : 0≤A := by unfold A; positivity
  refine ⟨P+A*B,by positivity,fun u => ⟨?_,fun _ d hd hd' a s => ?_⟩⟩
  · simpa only [add_zero] using (G u 0).mono (le_add_of_nonneg_right (mul_nonneg hA hB))
  have hc (k : K) : ‖mark σ u k‖ ≤ A*normalPacketWeight k := by
    rw [normalPacketWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    let w : Vertex l := ⟨u,fun _ => 0,0⟩
    simpa [A,w,Vertex.contact,Vertex.transferSize,contactAverage,chordShift] using F w σ hσ k
  obtain ⟨hs,hu⟩ := H d hd hd' a
  calc
    _ ≤ d^4 * (∑ j∈s,A*normalPacketWeight (boxMomentum d j+a)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hc _) (by positivity)
    _ ≤ d^4 * (A*(B*(d^4)⁻¹)) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hs.sum_le_tsum s (fun _ _ => by unfold normalPacketWeight; positivity)).trans hu) hA)
        (by positivity)
    _ = A*B := by field_simp
    _ ≤ _ := le_add_of_nonneg_left hP

theorem grid_mark_step {l : ℕ} (hC : 0≤C)
    (H : ∀ u : Fin (l+1) → UnitVector K, Repeated true n C (mark σ u))
    (u : Fin l → UnitVector K) (x : K) :
    Repeated true n (C*‖x‖) (diff x (mark σ u)) := by
  by_cases hz : x=0
  · subst x
    rw [show diff 0 (mark σ u) = 0 by funext k; simp [diff]]
    exact (repeated_zero ..).mono (mul_nonneg hC (norm_nonneg _))
  have hx := norm_pos_iff.mpr hz
  let v : UnitVector K := ⟨‖x‖⁻¹ • x,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hx.ne']⟩
  have hv : ‖x‖ • v.val = x := smul_inv_smul₀ hx.ne' x
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let F := fun (t : ℝ) (k : K) => mark σ (Fin.cons v u) (k+t • x)
  have hm : Measurable (fun z : K × ℝ => F z.2 z.1) :=
    (mark_continuous _ _).measurable.comp (measurable_fst.add (measurable_snd.smul_const _))
  have he : diff x (mark σ u) = ‖x‖ • (fun k => ∫ t,F t k ∂μ) := by
    funext k
    have hd (t : ℝ) : HasDerivAt (fun b : ℝ => mark σ u (k+b • x)) (‖x‖ • F t k) t := by
      have hh := (flat_mark_derivative σ v u k (t*‖x‖)).scomp t ((hasDerivAt_id t).mul_const ‖x‖)
      simpa only [F,Function.comp_def,id_eq,mul_smul,hv,one_mul] using hh
    have cont : Continuous (fun t : ℝ => ‖x‖ • F t k) :=
      continuous_const.smul ((mark_continuous _ _).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => hd t) (cont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one,integral_smul,one_smul,zero_smul,add_zero] at hh
    exact hh.symm
  rw [he]
  exact ((repeated_average μ F hm (ae_of_all _ fun t => (H _).shift (t • x))).scale _).mono
    (by rw [abs_of_nonneg hx.le,mul_comm])

theorem grid_marks (j l : ℕ) (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ u : Fin (l+1) → UnitVector K, Repeated true j C (mark σ u) := by
  induction j generalizing l with
  | zero => exact box_mark hσ l
  | succ j ih =>
    obtain ⟨C,hC,H⟩ := box_mark hσ l
    obtain ⟨D,hD,H'⟩ := ih (l+1)
    refine ⟨C+D,by positivity,fun u => ⟨(H u).mono (le_add_of_nonneg_right hD),fun x => ?_⟩⟩
    exact (grid_mark_step hD H' u x).mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (norm_nonneg _))

end UV.ChargedGrid