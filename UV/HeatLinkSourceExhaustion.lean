import UV.HeatLinkSourceElimination
import UV.HeatLinkSourceWindows
import Mathlib.Analysis.Normed.Group.Tannery

/-! Removing arbitrary exhausting momentum cutoffs after the common radial
integration. Every occurrence in a charged or photon matrix element has a
finite momentum footprint. Exhaustion makes no assumption about its rate. -/
noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Finset Set Filter Real UV.HeatLinkGround
open scoped ENNReal Topology
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

theorem word_sum {m σ r : ℝ} (hm : 0<m) (hs : 0<σ) (hr : 0<r) :
    Summable (fun y => ‖D.wordCoefficient m σ r y‖) ∧
      (∑' y,‖D.wordCoefficient m σ r y‖)=∑' z,‖D.bareAmplitude m σ r z‖ := by
  have S := (D.joint_sum hm hs hr).1
  have finite := D.eliminate m σ r ▸ S.tsum_ofReal_ne_top
  have T := ENNReal.summable_toReal finite
  have T' : Summable (fun y => ‖D.wordCoefficient m σ r y‖) := by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using T
  exact ⟨T',by simpa only [←ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) T',
    ←ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) S,ENNReal.toReal_ofReal (tsum_nonneg (fun _ => norm_nonneg _))]
    using congrArg ENNReal.toReal (D.eliminate m σ r)⟩

def chargedFootprint (y : WordModes G b) : Finset (NormalReciprocalLattice b) :=
  (univ.biUnion (fun i => Finset.univ.image (y.loops i))) ∪ (univ.biUnion (fun i => Finset.univ.image (y.paths i)))

def cutWeight (C P : Finset (NormalReciprocalLattice b)) (z : G.Modes b) : ℝ :=
  if chargedFootprint (D.liftModes z)⊆C ∧ Finset.univ.image (D.liftModes z).ends⊆P then 1 else 0

private theorem cut_mem (C P : Finset (NormalReciprocalLattice b)) (z : G.Modes b) :
    D.cutWeight C P z∈Icc (0:ℝ) 1 := by unfold cutWeight; split <;> simp

theorem exhausted {d m α : ℝ} (hd : 1<d) (J : Charge) (hm : 0<m) (hα : 0<α) (h : 2*α<d-1)
    (C P : ℕ→Finset (NormalReciprocalLattice b)) (hC : Tendsto C atTop atTop)
    (hP : Tendsto P atTop atTop) :
    let μ := commonLaw b m α (lowest hd J).u
    let f := fun W r => D.mass W m (sqrt (r^α)) r
    Integrable (f (fun _ => 1)) μ ∧
    Tendsto (fun n => ∫ r,f (D.cutWeight (C n) (P n)) r ∂μ) atTop (𝓝 (∫ r,f (fun _ => 1) r ∂μ)) := by
  intro μ f
  have oneI := (D.normalized_source_graph hd J hm hα h (W:=fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)).2
  have cutI n := (D.normalized_source_graph hd J hm hα h
    (fun z => (D.cut_mem (C n) (P n) z).1) (fun z => (D.cut_mem (C n) (P n) z).2)).2
  have aePos : ∀ᵐ r ∂μ, r∈Ioc (0:ℝ) 1 := by
    apply ae_smul_measure
    apply withDensity_absolutelyContinuous _ _ |>.ae_le
    exact ae_restrict_mem measurableSet_Ioc
  have win (z : G.Modes b) : ∀ᶠ n in atTop,D.cutWeight (C n) (P n) z=1 := by
    filter_upwards [hC.eventually (eventually_ge_atTop (chargedFootprint (D.liftModes z))),
      hP.eventually (eventually_ge_atTop (Finset.univ.image (D.liftModes z).ends))] with n hc hp
    exact if_pos ⟨hc,hp⟩
  refine ⟨oneI,tendsto_integral_of_dominated_convergence (f (fun _ => 1)) (fun n => (cutI n).aestronglyMeasurable) oneI ?_ ?_⟩
  · intro n
    filter_upwards [aePos] with r hr
    have hs := sqrt_pos.mpr (rpow_pos_of_pos hr.1 α)
    let W := D.cutWeight (C n) (P n)
    have hW := D.cut_mem (C n) (P n)
    have S := (D.masked_sum hm hs hr.1 (fun z => (hW z).1) (fun z => (hW z).2)).1
    have T := (D.joint_sum hm hs hr.1).1
    dsimp only [f,mass]
    rw [Real.norm_of_nonneg (tsum_nonneg (fun z => mul_nonneg (hW z).1 (norm_nonneg _)))]
    simp only [one_mul]
    exact S.tsum_le_tsum (fun z => mul_le_of_le_one_left (norm_nonneg _) (hW z).2) T
  · filter_upwards [aePos] with r hr
    have T := (D.joint_sum hm (sqrt_pos.mpr (rpow_pos_of_pos hr.1 α)) hr.1).1
    dsimp only [f,mass]
    apply tendsto_tsum_of_dominated_convergence T
    · intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [win z] with n hn
      rw [hn]
    · apply Eventually.of_forall
      intro n z
      have hW := D.cut_mem (C n) (P n) z
      rw [Real.norm_of_nonneg (mul_nonneg hW.1 (norm_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) hW.2

end UV.HeatLinkMarks.ChordGraph
