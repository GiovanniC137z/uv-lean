import UV.ZeroTorusLoss

/-! Pull the complete grid expressions back to the continuum cells. Measurability of sampled functions holds by countability, regardless of the behavior of the integrand away from the grid. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft

set_option maxHeartbeats 1400000
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m d : ℝ}

theorem sampled_meas (d : ℝ) (F : Chord h → ℂ) : Measurable (fun z => F (sample d z)) := by
  let id := fun z : Chord h => fun i => gridIndex d (z i)
  have hi : Measurable id := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact Int.measurable_floor.comp ((((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable.comp
      (measurable_pi_apply i)).div_const d))
  exact (measurable_of_countable (fun j : Modes h => F (grid d j))).comp hi

theorem sampled_error (ha : 0<a) (hm : 0<m) (e : ℝ)
    (U : Tests h t (Fin 2)) (first : ∀ v,Fin (G.r v)) :
    ∃ B : ℝ,0≤B ∧ ∀ (d : ℝ),0<d → d≤1 → ∀ (k : K),d≤‖k‖ →
      ∀ (tree : Fin t → Chord h → K),G.Conserves ![k,-k] tree →
      (∀ i : Modes h,Separated d (flow tree (grid d i))) →
      let F := G.torusDivided a m e d U k tree first
      let P := G.divided a m e U k tree
      Summable (fun j : Modes h => (d^4)^h • F (grid d j)) ∧
        ‖(∑' j : Modes h,(d^4)^h • F (grid d j)) -
          ∑' j : Modes h,(d^4)^h • P (grid d j)‖ ≤ B*d := by
  obtain ⟨C,hC,H⟩ := G.graph_replacement ha hm e first
  obtain ⟨D,hD,L⟩ := G.divided_envelope ha hm e
  let A := C*exp (10*a)^h
  have hA : 0≤A := by unfold A; positivity
  have hi := env_int h ha
  have hn (z : Chord h) : 0 ≤ env a z := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  refine ⟨A * (∫ z : Chord h,env a z),mul_nonneg hA (integral_nonneg hn),?_⟩
  intro d hd hu k hk tree hc hg F P
  have he (z : Chord h) : ‖F (sample d z) - P (sample d z)‖ ≤ (A*d)*env a z := by
    have hx : Separated d (flow tree (sample d z)) := hg (fun i => gridIndex d (z i))
    exact (H d hd hu U k hk tree hc _ hx).trans
      ((mul_le_mul_of_nonneg_left (env_sample ha hd hu z) (by positivity)).trans_eq
      (by unfold A; ring))
  have hj : Integrable (fun z => F (sample d z)-P (sample d z)) :=
    (hi.const_mul (A*d)).mono' ((sampled_meas d F).sub
      (sampled_meas d P)).aestronglyMeasurable (ae_of_all _ he)
  have hp : Integrable (fun z => P (sample d z)) := by
    apply (hi.const_mul (D*exp (10*a)^h)).mono' (sampled_meas d P).aestronglyMeasurable
    exact ae_of_all _ fun z => (L U k tree _).trans
      ((mul_le_mul_of_nonneg_left (env_sample ha hd hu z) hD).trans_eq (mul_assoc _ _ _).symm)
  have hf : Integrable (fun z => F (sample d z)) := by
    simpa only [Pi.add_def,sub_add_cancel] using hj.add hp
  have ht := chord_grid_sum hd F hf
  refine ⟨ht.summable,?_⟩
  rw [ht.tsum_eq,(chord_grid_sum hd P hp).tsum_eq,←integral_sub hf hp]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hj.norm (hi.const_mul _) he).trans_eq ?_)
  rw [integral_const_mul]
  ring

end UV.HeatLinkMarks.HeatSewing