import UV.ZeroBoxPlace
import UV.ZeroBoxVertex

/-! From the uncollapsed all-position photon insertion rules to the box-limit vertices. The hypotheses are on the labelled words before any integration. No Ward bounds, image estimates, or continuity of their averages are assumed. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {ι S L : Type} [Fintype ι] [DecidableEq ι] {H : RootedHopping ι} {m r : ℝ}
  {f : V → RootMomentum → ℂ} {a : Role}

theorem lower_spatial (hr : |r|≤1) (h : Placements H m r a f) (ha : a=.transverse) :
    Insertions H m .constant (f 0) := by
  subst a
  induction h with
  | atom w b hb =>
    cases b with
    | time => simp [Mark.role] at hb
    | space i t =>
      change Insertions H m .constant (fun x => (allSeats H m r (.space i t) 0 w.pieces x).trace)
      simp only [all_space]
      exact .spatial r hr i w
  | zero => exact .zero _
  | scale u _ ih => exact .scale (u 0) ih
  | add _ _ h k => exact .add h k

theorem lower_temporal (hr : |r|≤1) (h : Placements H m r a f) (ha : a=.temporal)
    {q : V} (hq : point q=0) :
    Insertions H m (.scalar (q 0)) (f q) := by
  subst a
  induction h with
  | atom w b hb =>
    cases b with
    | space i t => simp [Mark.role] at hb
    | time =>
      change Insertions H m (.scalar (q 0)) (fun x => (allSeats H m r .time q w.pieces x).trace)
      simp only [all_time H r m q hq]
      exact .temporal r hr (q 0) w
  | zero => exact .zero _
  | scale u _ ih => exact .scale (u q) ih
  | add _ _ h k => exact .add h k

variable [MeasurableSpace S] [DecidableEq L] [Fintype L] [Nonempty ι]
  {l : L → Role} {F : CTField (S × (L → V)) ℂ} {R : S → ℝ}

def Assembled (H : RootedHopping ι) (m : ℝ) (R : S → ℝ) (l : L → Role)
    (F : CTField (S × (L → V)) ℂ) :=
  ∀ i,l i≠.free → ∀ s : S,∀ q : L → V,
    Placements H m (R s) (l i) (fun p => F (s,Function.update q i p))

omit [Fintype L] in
theorem actual_completion (hm : 0<m) (μ : Measure S) [IsProbabilityMeasure μ]
    (hr : Measurable R) (hi : ∀ s,|R s|≤1)
    (h : Expression H m R F) (hw : Assembled H m R l F) : Complete H m μ l F := by
  obtain ⟨hu,_,hC⟩ := ct_loop_bounds (H:=H) (r:=R ∘ Prod.fst) (f:=F) hm (hr.comp measurable_fst)
    (fun x => hi x.1) (expression_jet hm h 0).base
  intro i
  constructor
  · intro hl q hq
    apply Insertions.average μ (fun s => F (s,q)) (uniform_joint μ (F:=F) hu hC q)
    intro s
    have he := lower_spatial (hi s) (hw i (by rw [hl];intro h';cases h') s q) hl
    have hup : Function.update q i 0=q := by rw [←hq,Function.update_eq_self]
    simpa only [hup] using he
  · intro hl q hp _
    apply Insertions.average μ (fun s => F (s,q)) (uniform_joint μ (F:=F) hu hC q)
    intro s
    have he := lower_temporal (hi s) (hw i (by rw [hl];intro h';cases h') s q) hl hp
    simpa only [Function.update_eq_self] using he

omit [Fintype L] in
theorem actual_vertex (hm : 0<m) (μ : Measure S) [IsProbabilityMeasure μ]
    (hr : Measurable R) (hi : ∀ s,|R s|≤1)
    (h : Expression H m R F) (hw : Assembled H m R l F) :
    Vertex H m l (imageSum μ F) (total μ F) :=
  .closed μ hr hi h (actual_completion hm μ hr hi h hw)

end UV.BoxLimit
