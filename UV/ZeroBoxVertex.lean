import UV.ZeroBoxWard

/-! At a corner use a rooted complete loop or the empty product for the closed sector of an open line. Derive both the rapid error and the simultaneous small-transfer estimate from the word structure. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {L ι : Type} [DecidableEq L] [Fintype L]
  [Fintype ι] [DecidableEq ι] {H : RootedHopping ι} {m : ℝ}

inductive Vertex (H : RootedHopping ι) (m : ℝ) (l : L → Role) :
    (ℝ → (L → V) → ℂ) → ((L → V) → ℂ) → Prop
  | vacant (h : ∀ i,l i=.free) : Vertex H m l (fun _ _ => 1) (fun _ => 1)
  | closed {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
      {r : S → ℝ} (hr : Measurable r) (hI : ∀ s,|r s|≤1)
      {F : CTField (S × (L → V)) ℂ}
      (h : Expression H m r F) (hc : Complete H m μ l F) :
      Vertex H m l (imageSum μ F) (total μ F)

variable {l : L → Role} {F : ℝ → (L → V) → ℂ} {f : (L → V) → ℂ}
variable [Nonempty ι]

theorem vertex_estimate (hm : 0<m) (h : Vertex H m l F f) :
    Corrects F f ∧ (∀ d,Measurable (F d)) ∧ Continuous f ∧
      ∃ A : ℝ,0≤A ∧ ∀ q,‖f q‖ ≤ A*∏ i,(l i).price (q i) := by
  cases h with
  | vacant he =>
    exact ⟨unchanged (A:=1) zero_le_one (by simp),fun _ => measurable_const,continuous_const,
      1,zero_le_one,by simp [he,Role.price]⟩
  | closed μ hr hI h hc =>
    obtain ⟨h₁,h₂⟩ := closed_correction hm μ hr hI h
    exact ⟨h₁,h₂,total_cont hm μ hr hI h,closed_gains hm μ hr hI h hc⟩

end UV.BoxLimit