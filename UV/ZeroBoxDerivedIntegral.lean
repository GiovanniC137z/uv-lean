import UV.ZeroBoxDerivedImages
import UV.ZeroBoxDerivedAssembly

/-! The single joint cube averages the entire labelled derivative.
Distributing this integral over the Jacobi expansion is justified
at each charged momentum, also on the grid. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

theorem Uses.average {p : CTVariation L} {b} (h : Uses p b)
    (F : Word L → (L → ℝ) → ℂ) (G : Word L → ℂ)
    (hw : ∀ l,Valid l b → Continuous (F l) ∧ (∫ t,F l t ∂cube L)=G l) :
    Continuous (collect F p) ∧ (∫ t,collect F p t ∂cube L)=collect G p := by
  induction h generalizing F G with
  | root vs => exact hw _ (.root _)
  | insert v vs _ ih =>
    apply ih (before (↑(v::vs)) F) (before (↑(v::vs)) G)
    intro l h
    exact hw _ (.insert (by simp) h)
  | add _ _ h k =>
    obtain ⟨hc,he⟩ := h F G hw
    obtain ⟨kc,ke⟩ := k F G hw
    refine ⟨hc.add kc,?_⟩
    simp only [collect,Pi.add_apply,integral_add (cube_integrable hc) (cube_integrable kc),he,ke]
  | neg _ h =>
    obtain ⟨hc,he⟩ := h F G hw
    refine ⟨hc.neg,?_⟩
    simp only [collect,Pi.neg_apply,integral_neg,he]

variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum)

def coefficient (l : Word L) : Mat := bill u r.val l • integrated H m u r q x l

def sampleAt : CTField (Args L) ℂ →+ ((L → ℝ) → ℂ) where
  toFun F t := F ((r,t),q) x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem closed_average {us : List L} (hn : us.Nodup) :
    (∫ t,closed H m u us ((r,t),q) x ∂cube L) =
      (collect (coefficient H m u r q x) (.mixed us)).trace := by
  let F := fun l t => (raw H m r.val u (r,t) q x l).trace
  let G := fun l => (coefficient H m u r q x l).trace
  let tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have h := uses_mixed us
  have he := h.map (sampleAt r q x) (kernel H m u) F (fun _ _ => rfl)
  have ht := h.map takeTrace (coefficient H m u r q x) G (fun _ _ => rfl)
  change (∫ t,sampleAt r q x (collect (kernel H m u) (.mixed us)) t ∂cube L)=
    takeTrace (collect (coefficient H m u r q x) (.mixed us))
  rw [he,ht]
  refine (h.average F G ?_).2
  intro l hl
  have hc : Continuous (fun t => raw H m r.val u (r,t) q x l) :=
    continuous_const.smul (atWord_cont H m u r q x l)
  refine ⟨tr.continuous.comp hc,?_⟩
  change (∫ t,tr (raw H m r.val u (r,t) q x l) ∂cube L)=tr (coefficient H m u r q x l)
  rw [← tr.integral_comp_comm (cube_integrable hc),raw_average H m u r q x
    (show l.sum.Nodup by rw [hl.mass];exact hn),coefficient]

open UV.CommonSink in
theorem closed_images {d : ℝ} (hd : 0<d) (hq : ∀ i,Grid d (point (q i)))
    (hx : Grid d x.2) {us : List L} (hn : us.Nodup) :
    (∫ t,closed H m u us ((r,t),q) x ∂cube L) =
      (collect (fun l => bill u r.val l • (∑' j,windingTerm H m u r q x d l j))
        (.mixed us)).trace := by
  rw [closed_average H m u r q x hn]
  simp only [(word_images H m u r q x hd hq hx _).tsum_eq,coefficient]

end UV.BoxLimit.Source
