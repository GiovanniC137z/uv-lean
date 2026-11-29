import UV.ContinueFourierHoppingPlacedMeasurable

/-! The actual hard and soft branches of each physical insertion, including
all prefix phases and normalized unit directions, are Borel in their
external transfers, fractions, and independent charged momenta. -/

noncomputable section
open MeasureTheory
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

variable {Z : Type*} [MeasurableSpace Z] {N : ℕ}

private theorem time_prefix {k : ℕ} (h : k≤N) (f : Fin k → Z → ℝ) (hf : ∀ i, Measurable (f i)) :
    borelFamily (fun z => alongPrefix k h (fun i => .timeShift (f i z))) :=
  borel_prefix _ _ (fun i => hopping_measurable_time_shift (hf i))

private theorem space_prefix {k : ℕ} (h : k≤N) (f : Fin k → Z → Spatial) (hf : ∀ i, Measurable (f i)) :
    borelFamily (fun z => alongPrefix k h (fun i => .spaceShift (f i z))) :=
  borel_prefix _ _ (fun i => hopping_measurable_space_shift (hf i))

private theorem pulse_one (j : Fin N) {ν : Z → ℝ} (hν : Measurable ν) :
    borelFamily (fun z => atSlot j (.pulse (ν z))) := borel_one j _
      (hopping_measurable_pulse (hν.comp measurable_fst) (measurable_fst.comp measurable_snd))

private theorem link_one (j : Fin N) (e : Z → UnitVector Spatial) (he : Measurable (fun z => (e z).val))
    {p : Z → Spatial} (hp : Measurable p) : borelFamily (fun z => atSlot j (.link (e z) (p z))) :=
  borel_one j _ (hopping_measurable_link he hp)

private theorem seg {k : ℕ} (i : Fin (k+1)) {s : Z → ℝ} (hs : Measurable s) :
    Measurable (fun z => segmentWeight (s z) i) := by
  unfold segmentWeight
  split <;> first | exact hs | exact measurable_const

private theorem difference_borel (j : Fin N) (i : Fin (j.val+1)) (t : Bool)
    {s θ η μ ν : Z → ℝ} {p : Z → Spatial} {v : Z → UnitVector Spatial}
    (hs : Measurable s) (ht : Measurable θ) (he : Measurable η) (hμ : Measurable μ)
    (hν : Measurable ν) (hp : Measurable p) (hv : Measurable (fun z => (v z).val)) :
    borelFamily (fun z => differenceTerm j i t (s z) (θ z) (η z) (μ z) (ν z) (p z) (v z)) := by
  apply borel_combine
  · cases t
    · exact borel_scale _ (link_one _ _ hv measurable_const)
        ((Complex.continuous_ofReal.measurable.comp hμ).mul (Complex.continuous_ofReal.measurable.comp (seg i hs)))
    · exact borel_scale _ (borel_one _ (fun _ => .timeDerivative) (by unfold HoppingSlotInsertion.factor; fun_prop))
        (Complex.continuous_ofReal.measurable.comp he)
  · exact borel_combine _ _ (time_prefix _ _ fun _ => ht.mul hν)
      (space_prefix _ _ fun i => (ht.mul (seg i hs)).smul hp)

def ElectricMark.borel (m : Z → ElectricMark) : Prop :=
  Measurable (fun z => (m z).frequency) ∧ Measurable (fun z => (m z).momentum) ∧
  ((∀ z, (m z).polarization=.density) ∨ ∃ e : Z → UnitVector Spatial,
    Measurable (fun z => (e z).val) ∧ ∀ z, (m z).polarization=.spatial (e z))

theorem ElectricMark.borel_placed (m : Z → ElectricMark) (hm : ElectricMark.borel m) (j : Fin N)
    (c : EndpointChoice j) {r : Z → ℝ × ℝ} (hr : Measurable r) :
    borelFamily (fun z => (m z).placedTerm j c (r z)) := by
  obtain ⟨hν,hp,hle⟩ := hm
  let ν := fun z => (m z).frequency
  let p := fun z => (m z).momentum
  let Q := fun z => Real.sqrt ((ν z)^2+‖p z‖^2)
  have hQ : Measurable Q := Real.continuous_sqrt.measurable.comp ((hν.pow_const 2).add (hp.norm.pow_const 2))
  have hv : Measurable (fun z => (orderedHopSoftDirection (p z)).val) :=
    measurable_subtype_coe.comp (measurable_orderedHopSoftDirection.comp hp)
  have hpre := borel_combine _ _ (time_prefix j.isLt.le (fun _ => ν) (fun _ => hν))
    (space_prefix j.isLt.le (fun _ => p) (fun _ => hp))
  rcases hle with hpol | ⟨e,he,hpol⟩
  · have hord := borel_combine _ _ hpre (pulse_one j hν)
    have hsoft := borel_combine _ _
      (difference_borel j c.1 c.2 (s := fun _ => 0) (η := fun _ => 0) (μ := fun _ => 1) (ν := fun _ => 0) measurable_const (measurable_snd.comp hr) measurable_const
        measurable_const measurable_const hp hv)
      (borel_combine _ _ (time_prefix j.isLt.le (fun _ => ν) (fun _ => hν)) (pulse_one j hν))
    unfold placedTerm
    simp only [routingRadius,hpol,ordinaryTerm]
    apply borel_ite (measurableSet_le hp.norm measurable_const)
    · exact hsoft
    · split <;> first | exact hord | exact borel_scale _ hord measurable_const
  · have hord := borel_scale _ (borel_combine _ _
      (borel_combine _ _ hpre (borel_one j (fun z => .timeShift (ν z)) (hopping_measurable_time_shift hν)))
      (link_one j e he hp)) (s := fun _ => -Complex.I) measurable_const
    have hsoft := borel_combine _ _
      (difference_borel j c.1 c.2 (measurable_fst.comp hr) (measurable_snd.comp hr)
        (hν.div hQ) (hp.norm.div hQ) hν hp hv)
      (borel_scale _ (link_one j e he (p := fun _ => 0) measurable_const) (s := fun _ => -Complex.I) measurable_const)
    unfold placedTerm
    simp only [routingRadius,hpol,ordinaryTerm]
    apply borel_ite (measurableSet_le hQ measurable_const)
    · exact hsoft
    · split <;> first | exact hord | exact borel_scale _ hord measurable_const

private theorem borel_join (L : List (Z → HoppingPlacement N)) (h : ∀ A ∈ L, borelFamily A) :
    borelFamily (fun z => HoppingPlacement.join (L.map (· z))) := by
  induction L with
  | nil => exact ⟨measurable_const,fun _ => measurable_const⟩
  | cons A L ih =>
    exact borel_combine _ _ (h A List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem combined_borel {M : ℕ} (m : Fin M → Z → ElectricMark) (hm : ∀ i, ElectricMark.borel (m i))
    (a : Fin M → Fin N) (c : (i : Fin M) → EndpointChoice (a i)) {r : Fin M → Z → ℝ × ℝ}
    (hr : ∀ i, Measurable (r i)) : borelFamily (fun z => combinedTerm (m · z) a c (r · z)) := by
  let f := fun i (z : Z) => (m i z).placedTerm (a i) (c i) (r i z)
  have h := borel_join (List.ofFn f) (by
    intro A ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ElectricMark.borel_placed (m i) (hm i) _ _ (hr i))
  simpa only [combinedTerm,List.map_ofFn,Function.comp_def,f] using h

end UV.SectorPlane.OrderedTwoBandPath
