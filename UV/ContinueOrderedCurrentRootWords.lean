import UV.ContinueOrderedCurrentRootJets
import UV.ContinueOrderedCurrentRootSpatial

/-! The closed rooted matrix word with every native spatial derivative and
every translated differentiated dressed propagator. Its ordered products
preserve the charged slot indices up to taking the final trace. -/

noncomputable section

open MeasureTheory Matrix Finset
open scoped SchwartzMap Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {Q : Type*} [MeasurableSpace Q] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "Mat" => Matrix ι ι ℂ
local instance rootedSlotMeasurable : MeasurableSpace Mat := borel _
local instance rootedSlotBorel : BorelSpace Mat := ⟨rfl⟩

structure RootWilsonRoute (Q : Type*) [MeasurableSpace Q] where
  order : ℕ
  direction : Fin order → UnitVector Spatial
  base : Q → Spatial
  photon : Fin order → Q → Spatial
  base_measurable : Measurable base
  photon_measurable : ∀ j, Measurable (photon j)

def RootWilsonRoute.value (w : RootWilsonRoute Q) (f : 𝓢(Spatial,Mat)) (s : Q) (k : Spatial) : Mat :=
  gradedWilsonMark f w.direction (w.base s) (fun j => w.photon j s) k

omit [Nonempty ι] in
theorem RootWilsonRoute.measurable (w : RootWilsonRoute Q) (f : 𝓢(Spatial,Mat)) :
    Measurable (fun z : Q × RootMomentum => w.value f z.1 z.2.2) :=
  rooted_wilson_measurable f w.direction (w.base_measurable.comp measurable_fst)
    (measurable_snd.comp measurable_snd) (fun j => (w.photon_measurable j).comp measurable_fst)

omit [Nonempty ι] in
theorem RootWilsonRoute.uniform (w : RootWilsonRoute Q) (f : 𝓢(Spatial,Mat)) (s : Q) :
    (∀ k, ‖w.value f s k‖ ≤ SchwartzMap.seminorm ℝ 0 w.order f) ∧ Integrable (w.value f s) ∧
      (∫ k, ‖w.value f s k‖) ≤ ∫ k, ‖iteratedFDeriv ℝ w.order f k‖ :=
  rooted_wilson_spatial_bounds _ _ _ _ _

structure RootCarrierRoute (Q : Type*) [MeasurableSpace Q] where
  directions : List RootMomentum
  shift : Q → RootMomentum
  measurable_shift : Measurable shift

def RootCarrierRoute.value (w : RootCarrierRoute Q) (H : RootedHopping ι) (m r : ℝ) (s : Q) (x : RootMomentum) : Mat :=
  rootedDirectional w.directions (H.inverse m r) (x+w.shift s)

omit [Nonempty ι] in
theorem RootCarrierRoute.uniform (w : RootCarrierRoute Q) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ r, |r| ≤ 1 → ∀ (s : Q) (x : RootMomentum),
      ‖w.value H m r s x‖ ≤ C*twoBandFrequencyBound m (x.1+(w.shift s).1) := by
  obtain ⟨C,hC,h⟩ := H.ordered_jet_bound hm w.directions
  exact ⟨C,hC,fun r hr s x => h r hr (x+w.shift s)⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem root_shift_measurable {F : ℝ × RootMomentum → Mat} (hF : Continuous F)
    (w : RootCarrierRoute Q) {r : Q → ℝ} (hr : Measurable r) :
    Measurable (fun z : Q × RootMomentum => F (r z.1, z.2 + w.shift z.1)) := by
  have ht : Measurable (fun z : Q × RootMomentum => (r z.1, z.2 + w.shift z.1)) :=
    (hr.comp measurable_fst).prodMk (measurable_snd.add (w.measurable_shift.comp measurable_fst))
  exact hF.measurable.comp ht

omit [Nonempty ι] in
theorem RootCarrierRoute.measurable (w : RootCarrierRoute Q) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) {r : Q → ℝ} (hr : Measurable r) :
    Measurable (fun z : Q × RootMomentum => w.value H m (r z.1) z.1 z.2) :=
  root_shift_measurable (F := fun z => rootedDirectional w.directions (H.inverse m z.1) z.2)
    (H.jet_continuous hm w.directions) w hr

structure RootWordSlot (Q : Type*) [MeasurableSpace Q] where
  carrier : RootCarrierRoute Q
  mark : Option (RootWilsonRoute Q)

def RootWordSlot.vertex (j : RootWordSlot Q) (H : RootedHopping ι) (s : Q) (k : Spatial) : Mat :=
  match j.mark with
  | none => 1
  | some w => w.value H.symbol s k

def RootWordSlot.value (j : RootWordSlot Q) (H : RootedHopping ι) (m r : ℝ) (s : Q) (x : RootMomentum) : Mat :=
  j.carrier.value H m r s x * j.vertex H s x.2

theorem RootWordSlot.uniform (j : RootWordSlot Q) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ r, |r| ≤ 1 → ∀ (s : Q) (x : RootMomentum),
      ‖j.value H m r s x‖ ≤ C*twoBandFrequencyBound m (x.1+(j.carrier.shift s).1) := by
  obtain ⟨D,hD,hh⟩ := j.carrier.uniform H hm
  have hV : ∃ A : ℝ, 0≤A ∧ ∀ s k, ‖j.vertex H s k‖ ≤ A := by
    cases h : j.mark with
    | none => exact ⟨1,zero_le_one,by simp [vertex,h]⟩
    | some w => exact ⟨_,apply_nonneg _ _,fun s k => by simpa only [vertex,h] using (w.uniform H.symbol s).1 k⟩
  obtain ⟨A,hA,hv⟩ := hV
  refine ⟨D*A,mul_nonneg hD hA,fun r hr s x => ?_⟩
  have hF : 0 ≤ twoBandFrequencyBound m (x.1+(j.carrier.shift s).1) := by unfold twoBandFrequencyBound; positivity
  exact (norm_mul_le _ _).trans ((mul_le_mul (hh r hr s x) (hv s x.2) (norm_nonneg _) (mul_nonneg hD hF)).trans_eq (by ring))

omit [Nonempty ι] in
theorem RootWordSlot.measurable (j : RootWordSlot Q) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) {r : Q → ℝ} (hr : Measurable r) :
    Measurable (fun z : Q × RootMomentum => j.value H m (r z.1) z.1 z.2) := by
  have hv : Measurable (fun z : Q × RootMomentum => j.vertex H z.1 z.2.2) := by
    cases h : j.mark with
    | none => simpa only [vertex,h] using (measurable_const (a := (1:Mat)) : Measurable (fun _ : Q × RootMomentum => (1:Mat)))
    | some w => simpa only [vertex,h] using w.measurable H.symbol
  exact (j.carrier.measurable H hm hr).mul hv

def rootWordTail (H : RootedHopping ι) (m r : ℝ) (s : Q) (x : RootMomentum) (js : List (RootWordSlot Q)) : Mat :=
  (js.map fun j => j.value H m r s x).prod

theorem root_tail_uniform (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (js : List (RootWordSlot Q)) :
    ∃ C : ℝ, 0≤C ∧ ∀ r, |r| ≤ 1 → ∀ s x, ‖rootWordTail H m r s x js‖ ≤ C := by
  induction js with
  | nil => exact ⟨1,zero_le_one,by simp [rootWordTail]⟩
  | cons j js ih =>
    obtain ⟨A,hA,hj⟩ := j.uniform H hm
    obtain ⟨B,hB,hl⟩ := ih
    refine ⟨A*m⁻¹*B,by positivity,fun r hr s x => ?_⟩
    have h := (hj r hr s x).trans (mul_le_mul_of_nonneg_left ((twoBand_resolvent_bound hm 0 _).2) hA)
    exact (norm_mul_le _ _).trans (mul_le_mul h (hl r hr s x) (norm_nonneg _) (by positivity))

omit [Nonempty ι] in
theorem root_tail_measurable (H : RootedHopping ι) {m : ℝ} (hm : 0<m) {r : Q → ℝ} (hr : Measurable r) (js : List (RootWordSlot Q)) :
    Measurable (fun z : Q × RootMomentum => rootWordTail H m (r z.1) z.1 z.2 js) := by
  induction js with
  | nil => exact measurable_const
  | cons j _ ih => exact (j.measurable H hm hr).mul ih

end UV.SectorPlane
