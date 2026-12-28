import UV.ZeroBoxSlots
import UV.CTRootedSource

/-! Continuity of translated contact derivatives at arbitrary finite order. The direction vectors are the original unit vectors. Coincident photon positions and zero transfers are allowed. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator SchwartzMap ComplexInnerProductSpace ContDiff
variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {E : Type} {q : Z → E → V}

variable {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [DecidableEq K] {H : RootedHopping ι} {m : ℝ} {r : Z → ℝ}

def Flowing : CTRootedVertex Z P → Prop
  | .temporal _ _ => True
  | .straight w _ _ => Continuous w.base ∧ ∀ i,Continuous (w.photon i)
  | .translated L _ _ _ => Continuous L.base ∧ ∀ i v,Continuous (L.coeff i v)

open CTTranslation

theorem translated_jets (L : CTTranslation Z P) (H : RootedHopping ι)
    (hL : Continuous L.base) (hC : ∀ i v,Continuous (L.coeff i v))
    {x : Z → RootMomentum} (hx : Continuous x) (vs : List P)
    {d : ℕ} (u : Fin d → UnitVector Spatial) {a : P → ℝ} (ha : ContDiff ℝ ∞ a) :
    Continuous (fun s => ctJet vs (L.mark H u a s (x s)) 0) := by
  induction vs using List.reverseRecOn generalizing d a with
  | nil =>
    simp only [ctJet,CTTranslation.mark,CTTranslation.kernel,CTTranslation.point,map_zero,add_zero]
    exact continuous_const.smul ((jet_cont H.symbol u).comp (hx.snd.add hL))
  | append_singleton vs v ih =>
    let J := fun i => L.mark H (Fin.cons (L.basis i) u) a
    let F := fun s x i y => (L.coeff i v s:ℂ) • J i s x y
    have hf (s : Z) (x : RootMomentum) (i : Fin L.count) : ContDiff ℝ ∞ (F s x i) :=
      (L.mark_smooth H _ ha s x).const_smul _
    have he (s : Z) (x : RootMomentum) :
        ctJet (vs ++ [v]) (L.mark H u a s x) 0 =
          (∑ i, (L.coeff i v s:ℂ) • ctJet vs (J i s x) 0) +
          ctJet vs (L.mark H u (ctJet [v] a) s x) 0 := by
      rw [ctJet_append,L.mark_line H u ha]
      change ctJet vs (fun y => (∑ i, F s x i y) + L.mark H u (ctJet [v] a) s x y) 0 = _
      rw [ctJet_add (ContDiff.sum (f := F s x) (fun i _ => hf s x i))
        (L.mark_smooth H u (ctJet_smooth ha [v]) s x),ctJet_sum _ _ (hf s x)]
      simp only [F,ctJet_factor]
    simp only [he]
    apply Continuous.add _ (ih u (ctJet_smooth ha [v]))
    exact continuous_finset_sum _ fun i _ =>
      (Complex.continuous_ofReal.comp (hC i v)).smul (ih (Fin.cons (L.basis i) u) ha)

theorem contact_cont [FirstCountableTopology Z] (H : RootedHopping ι)
    (w : CTRootedVertex Z P) (hw : Flowing w) {x : Z → RootMomentum}
    (hx : Continuous x) (hm : Measurable x) (v : P) (vs : List P) :
    Continuous (fun s => ctJet (v::vs) (w.W H s (x s)) 0) := by
  cases w with
  | temporal => exact continuous_const
  | straight w a ha =>
    have he (s : Z) :
        (CTRootedVertex.straight w a ha).W H s (x s) =
          fun y => (a y-a 0) • w.value H.symbol s (x s).2 := by
      funext y
      simp only [CTRootedVertex.W,(graded_fourier_wilson_contact H.symbol w.direction
        (w.base s) (fun j => w.photon j s) (x s).2).2]
      rfl
    simp only [he,ctJet_amp (ha.sub contDiff_const)]
    have hr := open_hop (fun _ : Z => fun _ : Empty => (0:OSFourSpace)) H w hw.1 hw.2 hm hx
    exact continuous_const.smul (continuous_iff_continuousAt.mpr
      fun z => hr.2 z (fun e => e.elim))
  | translated L u a ha =>
    have he (s : Z) :
        (CTRootedVertex.translated L u a ha).W H s (x s) =
          fun y => L.mark H u a s (x s) y + -L.mark H u a s (x s) 0 := by
      funext y
      simp only [CTRootedVertex.W,CTRootedVertex.displaced_eq,sub_eq_add_neg]
    simp only [he,ctJet_add (L.mark_smooth H u ha _ _) contDiff_const,ctJet_const,add_zero]
    exact translated_jets L H hw.1 hw.2 hx _ u ha

end UV.BoxLimit