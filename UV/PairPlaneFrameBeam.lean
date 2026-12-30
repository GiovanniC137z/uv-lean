import UV.PairPlaneFrameSphere

/-! Joint continuity of the unit-vector data, external factors and grounded loads for a varying beam. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

variable {Z : Type} [TopologicalSpace Z] {e u v : Z → Direction}
    (he : Continuous e) (hu : Continuous u) (hv : Continuous v)

theorem opposite_cont : Continuous opposite :=
  (continuous_subtype_val.neg).subtype_mk _

include he in
theorem direction_cont (i : Bool) :
    Continuous (fun z => if i then opposite (e z) else e z) := by
  cases i
  · exact he
  exact opposite_cont.comp he

include he hu hv in
theorem beam_joint :
    Continuous (fun z : ℝ × Z => beam (e z.2) (u z.2) (v z.2) z.1) := by
  refine Continuous.prodMk (continuous_pi ?_)
    ((continuous_pi ?_).prodMk (continuous_pi fun _ => continuous_fst))
  · intro i
    cases i
    · exact hu.comp continuous_snd
    exact hv.comp continuous_snd
  intro i
  exact (direction_cont he i).comp continuous_snd

include he in
theorem transfers_joint (u v : Z → Direction) (i : Bool) :
    Continuous (fun z : ℝ × Z => transfers (beam (e z.2) (u z.2) (v z.2) z.1) i) :=
  continuous_fst.smul ((direction_cont he i).subtype_val.comp continuous_snd)

include he in
theorem probes_joint {δ : Type} [Fintype δ] (T : Q →ₗᵢ[ℝ] WilsonBallSpace δ)
    (L : ℝ) (u v : Z → Direction) :
    Continuous (fun z : ℝ × Z => probes T L (beam (e z.2) (u z.2) (v z.2) z.1)) := by
  exact continuous_finset_prod _ (fun i _ => (shell_cont T L).comp (transfers_joint he u v i))

include he in
theorem routing_joint (G : Diagram) (u v : Z → Direction) :
    Continuous (fun z : ℝ × Z => routing G (e z.2) (u z.2) (v z.2) z.1) := by
  apply continuous_pi
  intro j
  unfold routing loads imbalance
  refine continuous_const.sub (continuous_finset_sum _ (fun i _ => ?_))
  by_cases h : G.ext i=some j
  · simp only [if_pos h]
    exact transfers_joint he u v i
  · simp only [if_neg h]
    exact continuous_const

end UV.PairPlane.Diagonal.Screen
