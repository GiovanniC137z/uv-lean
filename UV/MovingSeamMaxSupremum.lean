import UV.MovingSeamMaxRiemann

/-! Ordinary suprema over the full continuous slab. Compactness gives maximizers. Continuous observation at each time gives measurable pathwise suprema. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {E : Type} [NormedAddCommGroup E] {u : ℝ → E}

def height (T : ℝ) (u : ℝ → E) :=
  sSup ((fun x => ‖u x‖) '' Icc (0:ℝ) T)

theorem height_at (ht : 0 < T) (hu : Continuous u) :
    ∃ x ∈ Icc (0:ℝ) T, height T u = ‖u x‖ := by
  obtain ⟨x,hx,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hu.norm.continuousOn
  exact ⟨x,hx,IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hh hy⟩⟩

theorem height_ge (hu : Continuous u) {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) :
    ‖u x‖ ≤ height T u :=
  le_csSup (isCompact_Icc.bddAbove_image hu.norm.continuousOn) ⟨x,hx,rfl⟩

theorem height_nn (ht : 0 < T) (hu : Continuous u) : 0 ≤ height T u :=
  (norm_nonneg _).trans (height_ge hu (left_mem_Icc.mpr ht.le))

def width (T : ℝ) (u : ℝ → E) :=
  sSup ((fun q : ℝ × ℝ => ‖u q.2 - u q.1‖) '' (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T))

theorem width_ge (hu : Continuous u) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) T) (hy : y ∈ Icc (0:ℝ) T) :
    ‖u y - u x‖ ≤ width T u := by
  have c : Continuous (fun q : ℝ × ℝ => ‖u q.2-u q.1‖) :=
    ((hu.comp continuous_snd).sub (hu.comp continuous_fst)).norm
  exact le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image c.continuousOn)
    ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem width_at (ht : 0 < T) (hu : Continuous u) :
    ∃ x ∈ Icc (0:ℝ) T, ∃ y ∈ Icc (0:ℝ) T, x ≤ y ∧ width T u = ‖u y-u x‖ := by
  have c : Continuous (fun q : ℝ × ℝ => ‖u q.2-u q.1‖) :=
    ((hu.comp continuous_snd).sub (hu.comp continuous_fst)).norm
  have hn := nonempty_Icc.mpr ht.le
  obtain ⟨q,hq,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (hn.prod hn) c.continuousOn
  have he : width T u = ‖u q.2-u q.1‖ :=
    IsGreatest.csSup_eq ⟨⟨q,hq,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact h hz⟩
  rcases le_total q.1 q.2 with ha|ha
  · exact ⟨_,hq.1,_,hq.2,ha,he⟩
  exact ⟨_,hq.2,_,hq.1,ha,he.trans (norm_sub_rev ..)⟩

theorem width_nn (ht : 0 < T) (hu : Continuous u) : 0 ≤ width T u :=
  (norm_nonneg _).trans (width_ge hu (left_mem_Icc.mpr ht.le) (left_mem_Icc.mpr ht.le))

theorem width_le (ht : 0 < T) (hu : Continuous u) : width T u ≤ 2 * height T u := by
  obtain ⟨x,hx,y,hy,_,he⟩ := width_at ht hu
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (height_ge hu hy) (height_ge hu hx))

end UV.MovingChargedDepth.Maximal
