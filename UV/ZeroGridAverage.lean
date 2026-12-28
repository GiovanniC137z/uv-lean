import UV.ZeroGridRepeated

/-! A probability average of families of translated marks keeps the same bound independently of the total transfer. The proof accounts for every offset before averaging. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridAverageMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridAverageBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]

theorem box_average (f : S → K → M) (hm : Measurable (fun z : K × S => f z.2 z.1))
    (h : ∀ᵐ t ∂ν,Box true C (f t)) : Box true C (fun k => ∫ t,f t k ∂ν) := by
  refine ⟨cap_average ν f hm (h.mono fun _ ht => ht.base),fun _ d hd hd' a s => ?_⟩
  let v := fun j => boxMomentum d j + a
  have hi (j) : Integrable (fun t => ‖f t (v j)‖) ν :=
    (Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (h.mono fun _ ht => ht.base.bd (v j))).norm
  calc
    _ ≤ d^4 * ∑ j∈s, ∫ t,‖f t (v j)‖ ∂ν :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => norm_integral_le_integral_norm _))
        (by positivity)
    _ = ∫ t, d^4 * (∑ j∈s, ‖f t (v j)‖) ∂ν := by
      rw [integral_const_mul,integral_finset_sum _ (fun j _ => hi j)]
    _ ≤ ∫ _ : S,C ∂ν :=
      integral_mono_ae ((integrable_finset_sum s fun j _ => hi j).const_mul _)
        (integrable_const _) (h.mono fun _ ht => ht.grid rfl d hd hd' a s)
    _ = C := by simp

theorem repeated_average (F : S → K → M) (hm : Measurable (fun z : K × S => F z.2 z.1))
    (h : ∀ᵐ t ∂ν,Repeated true n C (F t)) :
    Repeated true n C (fun k => ∫ t,F t k ∂ν) := by
  induction n generalizing F C with
  | zero => exact box_average ν F hm (h.mono fun _ ht => ht.box)
  | succ n ih =>
    refine ⟨box_average ν F hm (h.mono fun _ ht => ht.box),fun x => ?_⟩
    have hi (k) : Integrable (fun t => F t k) ν :=
      (integrable_const C).mono' ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (h.mono fun _ ht => ht.box.base.bd k)
    have he : diff x (fun k => ∫ t,F t k ∂ν) = fun k => ∫ t,diff x (F t) k ∂ν := by
      funext k
      exact (integral_sub (hi _ ) (hi _)).symm
    rw [he]
    exact ih (fun t => diff x (F t))
      ((hm.comp ((measurable_fst.add_const x).prodMk measurable_snd)).sub hm)
      (h.mono fun _ ht => ht.2 x)

end UV.ChargedGrid