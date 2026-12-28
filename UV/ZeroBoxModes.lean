import UV.ZeroBoxDifferences
import UV.ZeroBoxGains

/-! Independent variations on the incident sector-plane momenta. Restrict to conserved or coincident momenta only after estimating the complete vertex. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]

def nudge (j : L × Fin 4) (t : ℝ) : L → V :=
  Pi.single j.1 (EuclideanSpace.single j.2 t)

def step (j : L × Fin 4) (t : ℝ) (x : S × (L → V)) :=
  (x.1,x.2+nudge j t)

theorem step_trans : Translations (step (L:=L) (S:=S)) := by
  refine ⟨?_,?_,?_⟩
  · intro i x
    have he : (EuclideanSpace.single i.2 (0:ℝ) : V)=0 := by
      ext j; simp [EuclideanSpace.single_apply]
    simp [step,nudge,he]
  · intro i j a b x
    simp only [step,add_right_comm x.2 (nudge j b)]
  intro i
  have hc : Continuous (nudge i) := by
    have he : nudge i = fun t : ℝ => t • nudge i 1 := by
      funext t
      ext j k
      by_cases hj : j=i.1
      · simp [nudge,hj,EuclideanSpace.single_apply]
      · simp [nudge,hj]
    rw [he]
    fun_prop
  exact (measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).add (hc.measurable.comp measurable_fst))

omit [Fintype L] in
theorem step_off (i j : L) (h : j≠i) (c : Fin 4) (t : ℝ) :
    nudge (i,c) t j = 0 := by simp [nudge,h]

omit [Fintype L] in
theorem nudge_sum (i : L) (x : V) :
    ∑ c : Fin 4,nudge (i,c) (x c) = Pi.single i x := by
  funext j
  rw [Finset.sum_apply]
  by_cases hj : j=i
  · subst j
    simp only [nudge,Pi.single_eq_same]
    ext k
    change (EuclideanSpace.proj k : V →L[ℝ] ℝ)
      (∑ c : Fin 4,EuclideanSpace.single c (x c)) = x k
    rw [map_sum]
    change (∑ c : Fin 4,(EuclideanSpace.single c (x c)) k) = x k
    simp [EuclideanSpace.single_apply]
  · simp [nudge,hj]

def Cancels (i : L) (w : V → ℝ) (f : S × (L → V) → ℂ) :=
  ∀ p : V,w p < 1 → ∃ y : V,(∀ j : Fin 4,‖y j‖ ≤ w p) ∧
    ∀ s : S,∀ q : L → V,q i=p+y → f (s,q)=0

omit [MeasurableSpace S] [Fintype L] in
theorem Cancels.other {i j : L} {w : V → ℝ} {f : S × (L → V) → ℂ}
    (h : Cancels j w f) (hne : j≠i) (c : Fin 4) (t : ℝ) :
    Cancels j w (delta step (i,c) t f) := by
  intro p hp
  obtain ⟨y,hy,hz⟩ := h p hp
  refine ⟨y,hy,fun s q hq => ?_⟩
  change f (s,q+nudge (i,c) t)-f (s,q)=0
  rw [hz s q hq,hz s _ (by rw [Pi.add_apply,step_off _ _ hne,hq,add_zero]),sub_zero]

end UV.BoxLimit