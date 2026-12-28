import UV.ZeroBoxRaw
import UV.ZeroBoxWilsonGrid

/-! Every closed word obeys a common spatial and frequency budget. In the single-propagator case the onsite grading cancels the leading frequency term before absolute values. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

open private root_one_pointwise from UV.ContinueOrderedCurrentRootTrace
variable (H : RootedHopping ι) {m : ℝ} (hm : 0<m)

include hm in
theorem raw_major (w : RootWilsonRoute Q) {A : ℝ} (hA : 0≤A) :
    ∃ B : ℝ,∀ s b c (T : RootMomentum → ℂ), Measurable T →
      (∀ x,‖T x‖≤A*(twoBandFrequencyBound m (x.1+b)*twoBandFrequencyBound m (x.1+c)*
        ‖w.value H.symbol s x.2‖)) → Raw B T := by
  obtain ⟨B,_,h⟩ := wilson_grid w H.symbol
  let D := max B (max (∫ k,‖iteratedFDeriv ℝ w.order H.symbol k‖)
    (SchwartzMap.seminorm ℝ 0 w.order H.symbol))
  refine ⟨A*(Real.pi/m)*D,fun s b c T hT ht => ?_⟩
  let P := fun t => twoBandFrequencyBound m (t+b)*twoBandFrequencyBound m (t+c)
  have hp : ∀ t,0≤P t := fun t => by unfold P twoBandFrequencyBound;positivity
  obtain ⟨hi,hb⟩ := twoBand_frequency_product hm b c
  have hb' : A*(∫ t,P t) ≤ A*(Real.pi/m) := mul_le_mul_of_nonneg_left hb hA
  let V := w.value H.symbol s
  have aux (z : Spatial → Spatial) (hz : Measurable z)
      (hiV : Integrable (fun p => ‖V (z p)‖)) (hV : (∫ p,‖V (z p)‖)≤D) :
      Integrable (fun x : RootMomentum => T (x.1,z x.2)) ∧
      (∫ x : RootMomentum,‖T (x.1,z x.2)‖)≤A*(Real.pi/m)*D := by
    have hi' := (hi.mul_prod hiV).const_mul A
    have he (x : RootMomentum) : ‖T (x.1,z x.2)‖ ≤ A*(P x.1*‖V (z x.2)‖) := ht _
    have hT' := hi'.mono' (hT.comp
      (measurable_fst.prodMk (hz.comp measurable_snd))).aestronglyMeasurable (ae_of_all _ he)
    refine ⟨hT',(integral_mono hT'.norm hi' he).trans ?_⟩
    rw [integral_const_mul,integral_prod_mul P (fun p => ‖V (z p)‖),←mul_assoc]
    exact mul_le_mul hb' hV (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hv := w.uniform H.symbol s
  have hi' := aux id measurable_id hv.2.1.norm (hv.2.2.trans ((le_max_left _ _).trans
    (le_max_right _ _)))
  refine ⟨hT,hi'.1,hi'.2,?_,fun t => A*P t*D,(hi.const_mul A).mul_const _,?_,?_⟩
  · intro d hd hd' a
    obtain ⟨hj,he⟩ := h d hd hd' s a
    exact aux _ ((floor_meas d).add_const a) hj (he.trans (le_max_left _ _))
  · rw [integral_mul_const,integral_const_mul]
    have hn : 0≤D := ((norm_nonneg _).trans (hv.1 0)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_right hb' hn
  intro t p
  refine (ht (t,p)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hv.1 p).trans
    ((le_max_right _ _).trans (le_max_right _ _))) (mul_nonneg hA (hp _))

variable [Nonempty ι]

include hm in
theorem word_bound (w : RootedClosedWord Q) :
    ∃ A : ℝ,∀ r,|r|≤1 → ∀ s, Raw A (w.value H m r s) := by
  have hpoint (W : RootedClosedWord Q) (r : ℝ) (s : Q) : Measurable (W.value H m r s) :=
    Measurable.of_uncurry_left (f := W.value H m r) (x := s)
      (W.measurable H hm (r := fun _ => r) measurable_const)
  cases w with
  | one w j =>
    obtain ⟨A,hA,h⟩ := root_one_pointwise H hm w j
    obtain ⟨B,hB⟩ := raw_major H hm w hA
    exact ⟨B,fun r hr s => hB s _ _ _ (hpoint _ _ _) (h r hr s)⟩
  | many w j k js =>
    obtain ⟨J,hJ,hj⟩ := j.uniform H hm
    obtain ⟨K,hK,hk⟩ := k.uniform H hm
    obtain ⟨D,hD,hd⟩ := root_tail_uniform H hm js
    let C := (Fintype.card ι:ℝ)*J*K*D
    have hC : 0≤C := by dsimp [C]; positivity
    obtain ⟨B,hB⟩ := raw_major H hm w hC
    refine ⟨B,fun r hr s => hB s (j.carrier.shift s).1 (k.carrier.shift s).1 _ (hpoint _ _ _) ?_⟩
    intro x
    let V := w.value H.symbol s x.2
    let F := twoBandFrequencyBound m
    have hF (z) : 0 ≤ F z := by unfold F twoBandFrequencyBound; positivity
    have h₁ := (norm_mul_le _ _).trans (mul_le_mul (hj r hr s x) (hk r hr s x) (norm_nonneg _) (mul_nonneg hJ (hF _)))
    have h₂ := (norm_mul_le _ _).trans (mul_le_mul h₁ (hd r hr s x) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hJ (hF _)) (mul_nonneg hK (hF _))))
    exact (graded_slot_trace_norm _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg V))) (Nat.cast_nonneg _)).trans_eq (by dsimp [C,V]; ring))

end UV.BoxLimit