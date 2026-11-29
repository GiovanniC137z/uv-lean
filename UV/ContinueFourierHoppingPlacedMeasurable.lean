import UV.ContinueOrderedHopSourceExpansion
import UV.ContinueFourierHoppingMeasurable

/-! Joint Borel dependence of an actual placement's Fourier word through its
original position densities. This permits the insertion types and their
number to change across the physical hard/soft surfaces. -/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace UV.SectorPlane

variable {Z : Type*} [MeasurableSpace Z] {N : ℕ}

def HoppingPlacement.slotFactors (P : HoppingPlacement N) (j : Fin N) (u : OrderedHopStep) : ℂ :=
  ((HoppingPlacement.atIndex P.insertions j).map (fun i => i.factor u)).prod

theorem HoppingPlacement.slotFactors_eq (P : HoppingPlacement N) (j : Fin N) (u : OrderedHopStep) :
    P.slotFactors j u = (P.insertions.map (fun i => if i.1=j then i.2.factor u else 1)).prod := by
  rcases P with ⟨c,L⟩
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases h : i.1=j
    all_goals simpa only [slotFactors,atIndex,List.filterMap_cons,h,ite_true,ite_false,List.map_cons,
      List.prod_cons,one_mul] using congrArg (fun t => (if i.1=j then i.2.factor u else 1)*t) ih

def HoppingPlacement.borelFamily (P : Z → HoppingPlacement N) : Prop :=
  Measurable (fun z => (P z).coefficient) ∧
  ∀ j, Measurable (fun t : Z × OrderedHopStep => (P t.1).slotFactors j t.2)

theorem HoppingPlacement.borel_combine (P Q : Z → HoppingPlacement N) (hP : borelFamily P) (hQ : borelFamily Q) :
    borelFamily (fun z => (P z).combine (Q z)) := by
  refine ⟨hP.1.mul hQ.1,fun j => ?_⟩
  have he (t : Z × OrderedHopStep) : ((P t.1).combine (Q t.1)).slotFactors j t.2 =
      (P t.1).slotFactors j t.2 * (Q t.1).slotFactors j t.2 := by
    simp only [slotFactors_eq,combine,List.map_append,List.prod_append]
  simp_rw [he]
  exact (hP.2 j).mul (hQ.2 j)

theorem HoppingPlacement.borel_scale (P : Z → HoppingPlacement N) (hP : borelFamily P)
    {s : Z → ℂ} (hs : Measurable s) : borelFamily (fun z => (P z).scale (s z)) :=
  ⟨hs.mul hP.1,hP.2⟩

theorem HoppingPlacement.borel_one (j : Fin N) (i : Z → HoppingSlotInsertion)
    (h : Measurable (fun t : Z × OrderedHopStep => (i t.1).factor t.2)) :
    borelFamily (fun z => atSlot j (i z)) := by
  refine ⟨measurable_const,fun l => ?_⟩
  by_cases hl : j=l
  · simpa only [slotFactors_eq,atSlot,List.map_singleton,List.prod_singleton,if_pos hl] using h
  · simp only [slotFactors_eq,atSlot,List.map_singleton,List.prod_singleton,if_neg hl]
    exact measurable_const

theorem HoppingPlacement.borel_prefix {k : ℕ} (hk : k≤N) (i : Fin k → Z → HoppingSlotInsertion)
    (h : ∀ j, Measurable (fun t : Z × OrderedHopStep => (i j t.1).factor t.2)) :
    borelFamily (fun z => alongPrefix k hk (i · z)) := by
  refine ⟨measurable_const,fun l => ?_⟩
  simp only [slotFactors_eq,alongPrefix,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  apply Finset.measurable_prod
  intro j _
  by_cases he : Fin.castLE hk j=l
  · simp only [he,if_true]; exact h j
  · simp only [if_neg he]; exact measurable_const

theorem HoppingPlacement.borel_ite {p : Z → Prop} [DecidablePred p] (h : MeasurableSet {z | p z})
    (P Q : Z → HoppingPlacement N) (hP : borelFamily P) (hQ : borelFamily Q) :
    borelFamily (fun z => if p z then P z else Q z) := by
  refine ⟨?_,fun j => ?_⟩
  · simp only [apply_ite (fun w : HoppingPlacement N => w.coefficient)]
    exact Measurable.ite h hP.1 hQ.1
  · have he (t : Z × OrderedHopStep) : (if p t.1 then P t.1 else Q t.1).slotFactors j t.2 =
        if p t.1 then (P t.1).slotFactors j t.2 else (Q t.1).slotFactors j t.2 := by split_ifs <;> rfl
    simp_rw [he]
    exact Measurable.ite (measurable_fst h) (hP.2 j) (hQ.2 j)

theorem hopping_measurable_time_shift {b : Z → ℝ} (hb : Measurable b) :
    Measurable (fun t : Z × OrderedHopStep => (HoppingSlotInsertion.timeShift (b t.1)).factor t.2) := by
  unfold HoppingSlotInsertion.factor openingFourierWave
  fun_prop

theorem hopping_measurable_space_shift {b : Z → Spatial} (hb : Measurable b) :
    Measurable (fun t : Z × OrderedHopStep => (HoppingSlotInsertion.spaceShift (b t.1)).factor t.2) := by
  unfold HoppingSlotInsertion.factor twoBandDisplacementWave
  fun_prop

theorem hopping_measurable_link {e : Z → UnitVector Spatial} (he : Measurable fun z => (e z).val)
    {p : Z → Spatial} (hp : Measurable p) :
    Measurable (fun t : Z × OrderedHopStep => (HoppingSlotInsertion.link (e t.1) (p t.1)).factor t.2) := by
  let A := fun t : (Z × OrderedHopStep) × ℝ => Complex.I*(⟪t.1.2.2,(e t.1.1).val⟫:ℝ) *
    twoBandDisplacementWave (p t.1.1) (t.2 • t.1.2.2)
  have hA : Measurable A := by
    unfold A twoBandDisplacementWave
    have hx : Measurable (fun t : (Z × OrderedHopStep) × ℝ => (e t.1.1).val) :=
      he.comp (measurable_fst.comp measurable_fst)
    have hh : Measurable (fun t : (Z × OrderedHopStep) × ℝ => ⟪t.1.2.2,(e t.1.1).val⟫) :=
      continuous_inner.measurable.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk hx)
    fun_prop (disch := assumption)
  exact (hA.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Set.Icc 0 1))).measurable

private theorem bare_measurable (s σ : ℝ) : Measurable (hoppingSlotDensity (HoppingPlacement.barePair s) σ) := by
  let T := HoppingPlacement.barePair s
  have hK : Measurable (T.2.positionDensity σ) := by
    unfold HoppingSpatialSlot.positionDensity twoBandFourierLinkKernel
    simp only [T,HoppingPlacement.barePair,List.ofFn_zero,twoBand_link_variations_eval,List.prod_nil]
    unfold twoBandDisplacementDensity twoBandDisplacementWave
    fun_prop
  exact (T.1.position_measurable.comp measurable_fst).mul (hK.comp measurable_snd)

theorem hopping_placed_slot_transform (σ : ℝ) (hσ : 0<σ) {s : ℝ} (hs : s ≠ 0)
    (A : HoppingPlacement N) (j : Fin N) (p : OrderedHopStep) :
    let S := hoppingPlacedSlot (HoppingPlacement.atIndex A.insertions j) (HoppingPlacement.barePair s)
    S.1.value p.1*(S.2.value σ p.2 : ℂ) = ∫ x : OrderedHopStep,
      (orderedHopWave p.1 x.1*orderedHopWave p.2 x.2)*(A.slotFactors j x*hoppingSlotDensity (HoppingPlacement.barePair s) σ x) := by
  intro S
  have hS : S.1.signedMass ≠ 0 := by rwa [show S.1.signedMass=s from hopping_placed_mass _ _]
  unfold HoppingSpatialSlot.value
  rw [←S.1.position_transform hS,← orderedHop_spatial_symbol 1 hσ S.2.direction S.2.shift S.2.marks]
  unfold orderedHopFourier
  rw [←integral_prod_mul,←Measure.volume_eq_prod]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold HoppingPlacement.slotFactors
  rw [← hopping_placed_density (HoppingPlacement.atIndex A.insertions j) (HoppingPlacement.barePair s) σ x]
  change _ = (_*_)*(S.1.positionDensity x.1*S.2.positionDensity σ x.2)
  unfold HoppingSpatialSlot.positionDensity
  ring

theorem HoppingPlacement.measurable_charged (P : Z → HoppingPlacement (N+2)) (hP : borelFamily P)
    {sign : Fin (N+2) → ℝ} (hs : ∀ j, sign j ≠ 0) {σ : ℝ} (hσ : 0<σ) (g : ℝ) :
    Measurable (fun t : Z × OrderedHopStep => ((P t.1).chargedLoop sign).word g σ t.2) := by
  let A := fun (j : Fin (N+2)) (t : (Z × OrderedHopStep) × OrderedHopStep) =>
    (orderedHopWave t.1.2.1 t.2.1*orderedHopWave t.1.2.2 t.2.2)*
      ((P t.1.1).slotFactors j t.2*hoppingSlotDensity (barePair (sign j)) σ t.2)
  have hA (j) : Measurable (A j) := by
    let q := fun t : (Z × OrderedHopStep) × OrderedHopStep => (t.1.1,t.2)
    have hq : Measurable q := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (show Measurable (fun t : (Z × OrderedHopStep) × OrderedHopStep =>
      orderedHopWave t.1.2.1 t.2.1*orderedHopWave t.1.2.2 t.2.2) by unfold orderedHopWave; fun_prop).mul
        (((hP.2 j).comp hq).mul ((bare_measurable _ _).comp measurable_snd))
  have hslot j : Measurable (fun t : Z × OrderedHopStep => ∫ x, A j (t,x)) :=
    (hA j).stronglyMeasurable.integral_prod_right'.measurable
  have hw (t : Z × OrderedHopStep) : ((P t.1).chargedLoop sign).word g σ t.2 =
      (g:ℂ)^(N+2)*∏ j, ∫ x, A j (t,x) := by
    simp only [HoppingFourierLoop.word,chargedLoop,Complex.ofReal_prod,← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ => hopping_placed_slot_transform _ hσ (hs j) _ _ _
  simp_rw [hw]
  exact measurable_const.mul (Finset.measurable_prod _ fun j _ => hslot j)

end UV.SectorPlane
