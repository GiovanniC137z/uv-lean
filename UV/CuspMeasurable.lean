import UV.CuspSelection
import UV.ThermalPairProjectedRealization
import UV.ThermalPairInteractionStanding

/-! Dependence of the physical standing-wave interaction on one shared
positive depth, including both adjoints and the full momentum series. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory Real UV.SectorPlane Filter ContinuousLinearMap
open scoped ComplexConjugate

private theorem finite_meas {X I B : Type} [MeasurableSpace X] [NormedAddCommGroup B]
    (f : X → I → B) (hf : ∀ i, StronglyMeasurable (fun x => f x i)) (s : Finset I) :
    StronglyMeasurable (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact stronglyMeasurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private theorem series_meas {X I B : Type} [MeasurableSpace X] [Countable I] [NormedAddCommGroup B]
    (f : X → I → B) (hf : ∀ i, StronglyMeasurable (fun x => f x i))
    (hs : ∀ x, Summable (f x)) :
    StronglyMeasurable (fun x => ∑' i, f x i) :=
  stronglyMeasurable_of_tendsto atTop (finite_meas f hf) (tendsto_pi_nhds.mpr fun x => (hs x).hasSum)

private theorem field_meas (a : Fin 4) {d V κ : ℝ} (hd : 0<d) (hV : 0<V) (hκ : 0<κ)
    (L : ℝ) : StronglyMeasurable (fun z : Depth × Space => torusField a d V κ z.1 (position L z.2)) := by
  apply series_meas (fun z : Depth × Space => fun i => heatCoefficient d V κ z.1 (position L z.2) i • torusMode a i)
  · intro i
    have hc : Continuous (fun p : ℝ × ChargeSpatialMomentum => heatCoefficient d V κ p.1 p.2 i) := by
      unfold heatCoefficient
      fun_prop
    exact (hc.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((position_measurable L).comp measurable_snd))).stronglyMeasurable.smul stronglyMeasurable_const
  · intro z
    apply smear_summable (torus_mode_car a)
    obtain ⟨_,_,bound⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd)
      (a := 2*κ*z.1.val) (mul_pos (by positivity) z.1.2.1)
    have hg := (bound 1 (by norm_num) le_rfl 0).1
    simp only [mul_one,add_zero] at hg
    simpa only [heatCoefficient_square hV] using hg.div_const V

set_option maxHeartbeats 400000 in
private theorem projection_meas {d V κ L : ℝ} (hd : 0<d) (hV : 0<V) (hκ : 0<κ)
    (v : Lp ℂ 2 (measure L)) :
    StronglyMeasurable (fun r : Depth => projection d V κ r (position L) direction v) := by
  have hp : StronglyMeasurable (fun z : Depth × Space =>
      torusCurrent d V κ z.1 (position L z.2) (direction z.2)) := by
    unfold torusCurrent pairCreation
    apply finite_meas
    intro a
    apply finite_meas
    intro b
    let s := fun i : Fin 3 => spinPair (direction (i,0)) a b
    have hsp : StronglyMeasurable (fun z : Depth × Space => spinPair (direction z.2) a b) :=
      ((measurable_of_countable s).comp (measurable_fst.comp measurable_snd)).stronglyMeasurable
    have A := (field_meas (a.castAdd 2) hd hV hκ L).star
    have B := (field_meas (Fin.natAdd 2 b) hd hV hκ L).star
    exact hsp.smul (A.mul B)
  exact StronglyMeasurable.integral_prod_right' (ν := measure L)
    (((Lp.stronglyMeasurable v).comp_measurable measurable_snd).star.smul (hp.add hp.star))

/-- Borel dependence on depth on the common photon form domain. The
spatial projections use the same transverse unit modes at every depth. -/
theorem projected_measurable [MeasurableSpace MatterOccupation] [BorelSpace MatterOccupation]
    {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (g : ℝ) (x : domain (2*Real.pi/L)) :
    let d := 2*Real.pi/L
    let hd : 0<d := div_pos (by positivity) hL
    Measurable (fun r : Depth => projectedInteraction hd (pow_pos hL 3) hκ r.2.1 g
      (position L) direction (standingMode hd L) (standing_modes_orthonormal hd hL) x) := by
  intro d hd
  let v := standingMode hd L
  let J := fun (r : Depth) j => projection d (L^3) κ r (position L) direction (v j)
  apply StronglyMeasurable.measurable
  apply series_meas (fun r : Depth => term hd r g (J r) x)
  · intro j
    have hc : Continuous (fun r : Depth => ((g/sqrt 2*exp (-r.val*photonFrequency d j)*
        sqrt (photonFrequency d j):ℝ):ℂ)) := by fun_prop
    have ha (z : MatterOccupation) : Continuous (fun T : EndOp => T z) := by fun_prop
    have hm : StronglyMeasurable (fun r => J r j) := projection_meas hd (pow_pos hL 3) hκ _
    exact hc.stronglyMeasurable.smul (((ha _).comp_stronglyMeasurable hm).add
      (((ha _).comp adjoint.continuous).comp_stronglyMeasurable hm))
  · intro r
    exact (term_absolute hd r.2.1 g (J r)
      (projectedInteractionBound_nonnegative (μ := measure L) d (L^3) κ r)
      (fun j => projection_norm hd (pow_pos hL 3) (mul_pos hκ r.2.1) (v j)
        ((standing_modes_orthonormal hd hL).norm_eq_one j)) x).of_norm

end UV.ThermalPair.Smeared.Interaction.Cube
