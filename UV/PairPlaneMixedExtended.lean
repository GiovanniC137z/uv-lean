import UV.PairPlaneMixedTotal

/-! Measurability of the entire moving simplex in the product of time, interpolation, simplex and momentum variables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {δ : Type} [Fintype δ]
    (T : Momentum →ₗᵢ[ℝ] WilsonBallSpace δ) (L m : ℝ)

def ambient (j n : ℕ) : Measure (Point j n) :=
  (cube (Fin n)).prod (volume.prod volume)

instance ambient_finite_pieces (j n : ℕ) : SigmaFinite (ambient j n) := by
  unfold ambient
  infer_instance

def admitted (j n : ℕ) : Set (ℝ × Point j n) :=
  {x | x.2.2.1 ∈ simplex j x.1}

theorem measurable_admitted (j n : ℕ) : MeasurableSet (admitted j n) := by
  change MeasurableSet ({x : ℝ × Point j n | ∀ i, 0 < x.2.2.1 i} ∩
    {x | (∑ i, x.2.2.1 i) < x.1})
  apply MeasurableSet.inter
  · rw [setOf_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt (by fun_prop) measurable_fst

def extended (a : Axes n) (q : Wave n) (x : ℝ × Point j n) :=
  (admitted j n).indicator (fun z => eval T L m a q z.1 z.2) x

theorem extended_meas (a : Axes n) (q : Wave n) (j : ℕ) :
    Measurable (extended (j:=j) T L m a q) := by
  have h : Continuous (fun x : ℝ × Point j n => eval T L m a q x.1 x.2) := by
    unfold eval density vertex factor
    exact Continuous.mul (by fun_prop) (continuous_finset_sum _ fun v _ =>
      insertion_continuous a q v)
  exact h.measurable.indicator (measurable_admitted _ _)

theorem extended_section (a : Axes n) (q : Wave n) (t : ℝ) (j : ℕ) :
    (∫⁻ x, ‖extended T L m a q (t,x)‖ₑ ∂ambient j n) =
      ∫⁻ x, ‖eval T L m a q t x‖ₑ ∂law j n t := by
  have h : Measurable (fun p : Point j n => ‖extended T L m a q (t,p)‖ₑ) :=
    ((extended_meas T L m a q j).enorm.comp (measurable_const.prodMk measurable_id))
  rw [ambient,lintegral_prod _ h.aemeasurable,eval_lintegral]
  apply lintegral_congr
  intro θ
  have hs : Measurable (fun p : Times j × Momentum => ‖extended T L m a q (t,θ,p)‖ₑ) :=
    h.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hs.aemeasurable,amount,← lintegral_indicator (simplex_measurable j t)]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ simplex j t <;> simp [extended,admitted,hu,eval,Set.indicator]

end UV.PairPlane.Rooted
