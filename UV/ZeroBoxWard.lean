import UV.ZeroBoxExpression
import UV.ZeroBoxInsertion

/-! Completeness is tested before integrating the circulation. No condition is imposed on any integrated value or on any finite-volume Ward identity. The missing temporal zero follows by varying the incident geometric-time momentum alone. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : RootedHopping ι} {m : ℝ} (hm : 0<m)
local notation "Args" => S × (L → V)
variable (μ : Measure S) [IsProbabilityMeasure μ] {r : S → ℝ}
  (hr : Measurable r) (hI : ∀ s,|r s|≤1) {F : CTField (S × (L → OSFourSpace)) ℂ}

def collapsed (μ : Measure S) (F : CTField (S × (L → OSFourSpace)) ℂ) (q : L → V) :=
  fun z => ∫ s,F (s,q) z ∂μ

def Complete (H : RootedHopping ι) (m : ℝ) (μ : Measure S) (l : L → Role)
    (F : CTField (S × (L → OSFourSpace)) ℂ) :=
  ∀ i : L,(l i=.transverse → ∀ q : L → V,q i=0 →
    Insertions H m .constant (collapsed μ F q)) ∧
    (l i=.temporal → ∀ q : L → V,point (q i)=0 → q i 0≠0 →
      Insertions H m (.scalar (q i 0)) (collapsed μ F q))

variable {l : L → Role}
include hm hr hI

omit [Fintype L] in
theorem closed_zero (h : Expression H m r F) {q : L → V} {p : Probe} (hp : p.regular)
    (hi : Insertions H m p (collapsed μ F q)) : total μ F q=0 := by
  obtain ⟨hu,_,hC⟩ := ct_loop_bounds (H:=H) (r:=r ∘ Prod.fst) (f:=F) hm (hr.comp measurable_fst)
    (fun x => hI x.1) (expression_jet hm h 0).base
  unfold total full
  rw [integral_integral_swap (f:=fun s x => F (s,q) x) (uniform_joint μ (F:=F) hu hC q)]
  exact (integrated_zero H hm hp hi).2

theorem closed_gains (h : Expression H m r F) (hc : Complete H m μ l F) :
    ∃ C : ℝ,0≤C ∧ ∀ q : L → V,‖total μ F q‖ ≤ C*∏ i,(l i).price (q i) := by
  obtain ⟨A,hA,hx⟩ := total_mixed hm μ hr hI h (Finset.univ : Finset L).card
  have hz (i : L) :
      Cancels i (l i).price (fun z : Unit × (L → V) => total μ F z.2) := by
    apply role_zero (f:=total μ F) i (l i)
    · exact fun hi q hq => closed_zero hm μ hr hI h (p:=.constant) trivial ((hc i).1 hi q hq)
    intro hi q hq
    exact extend_temporal (total_cont hm μ hr hI h) i (fun y hy hn =>
      closed_zero hm μ hr hI h (p:=.scalar _) hn ((hc i).2 hi y hy hn)) hq
  exact ⟨(4:ℝ)^(Finset.univ : Finset L).card*A,by positivity,fun q =>
    all_soft (fun i => (l i).price) (fun i => (l i).nonneg) Finset.univ hx hA
      (fun i _ => hz i) () q⟩

omit [Fintype L] in
theorem closed_correction (h : Expression H m r F) :
    Corrects (imageSum μ F) (total μ F) ∧ ∀ d,Measurable (imageSum μ F d) :=
  average_winding hm μ hr hI (expression_jet hm h 0).base

end UV.BoxLimit