import UV.MagneticRateComparison

/-! There is no freedom in the horizontal fibre evolution. Agreement of
the infinitesimal action on the stated normal graph suffices. The
comparison uses the dense family of individual normal eigenmodes. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {U V : ℝ → NOp} {T x : ℝ} (d : RadialRate)

theorem Flow.unique_vector (h : Flow U) (g : Flow V) (hT : 0≤T)
    (incl : ∀ v w : ModeSpace,HasDerivWithinAt (fun t => V t v) (-w) (Ioi 0) 0 →
      HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0)
    {v w : ModeSpace} (hv : HasDerivWithinAt (fun t => V t v) (-w) (Ioi 0) 0) :
    U T v=V T v := by
  have hr (s : ℝ) (hs : s∈Ico 0 T) :
      HasDerivWithinAt (meeting U V v T) 0 (Ici s) s := by
    have hd := g.transport hs.1 hv
    exact h.meeting_right g hs (incl _ _ hd) hd
  have hc := constant_of_has_deriv_right_zero (h.meeting_cont g v T) hr T ⟨hT,le_rfl⟩
  simpa only [meeting,sub_self,h.initial,g.initial,sub_zero,
    ContinuousLinearMap.one_apply] using hc.symm

theorem mode_graph (i : ModeIndex) :
    normalGraph (modes i) ((modeRate i:ℂ) • modes i) := by
  classical
  intro j
  change (modeRate i:ℂ) * modes i j=(modeRate j:ℂ) * modes i j
  by_cases h : j=i
  · subst j;rfl
  have he : modes i j=0 := by
    change modes.repr (modes i) j=0
    rw [modes.repr_self,lp.single_apply,Pi.single_apply,if_neg h]
  rw [he,mul_zero,mul_zero]

theorem physical_unique (hx : 0≤x) (hT : 0≤T) (hu : Flow U)
    (ha : ∀ v w : ModeSpace, normalGraph v (w-x • rate (physical d) v) →
      HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0) :
    U T=fibre (physical d) x T := by
  obtain ⟨hi,hs,hc,hb,hg⟩ := physical_evolution d hx
  have h : Flow (fibre (physical d) x) := ⟨hi,hs,hc,hb⟩
  have he (i : ModeIndex) : U T (modes i)=fibre (physical d) x T (modes i) := by
    apply hu.unique_vector h hT (fun v w hv => ha v w ((hg v w).mp hv))
      (w:=(modeRate i:ℂ) • modes i + x • rate (physical d) (modes i))
    rw [hg,add_sub_cancel_right]
    exact mode_graph i
  apply ContinuousLinearMap.ext
  intro v
  apply ((U T).hasSum (modes.hasSum_repr v)).unique
  apply ((fibre (physical d) x T).hasSum (modes.hasSum_repr v)).congr_fun
  intro i
  simp only [map_smul,he]

/-- Existence, the full generator graph and uniqueness, on every
nonnegative squared horizontal momentum, with no smallness condition. -/
theorem physical_identification (hx : 0≤x) :
    ∃ V : ℝ → NOp, Flow V ∧
      (∀ v w : ModeSpace,HasDerivWithinAt (fun t => V t v) (-w) (Ioi 0) 0 ↔
        normalGraph v (w-x • rate (physical d) v)) ∧
      (∀ U,Flow U → (∀ v w : ModeSpace,normalGraph v (w-x • rate (physical d) v) →
        HasDerivWithinAt (fun t => U t v) (-w) (Ioi 0) 0) → EqOn U V (Ici 0)) ∧
      V=fibre (physical d) x := by
  obtain ⟨hi,hs,hc,hb,hg⟩ := physical_evolution d hx
  exact ⟨_,⟨hi,hs,hc,hb⟩,hg,fun _ hu ha _ ht => physical_unique d hx ht hu ha,rfl⟩

end UV.HorizontalField
