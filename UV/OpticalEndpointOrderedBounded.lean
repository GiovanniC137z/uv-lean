import UV.OpticalEndpointOrderedEdge

/-! One spatial price suffices for each trace. Boundedness on an individual path follows from continuity on the closed slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel

variable (p:M.Path) (A:Flux) (e:ℝ)
theorem edge_envelope (i:Bool) (x y:TwoBandPoint) :
    ‖M.edgeValue p A e i x y‖≤M.duration x.1 y.1 *
      (|M.g| * M.images (M.lapseAt p y.1) x.2 y.2) := by
  rw [edgeValue,norm_mul]
  refine mul_le_mul (M.timeSlots.bareSlot_le ..) ?_ (norm_nonneg _)
    (M.timeSlots.bareDecay_range ..).1.le
  unfold stepSpace
  split
  · exact M.images_abs ..
  · rw [norm_zero]
    exact mul_nonneg (abs_nonneg _) (twoBand_heat_envelope_nonneg ..)

def anchorRate (t:ℝ) := M.demand p (M.clip t)
theorem anchor_nn (t:ℝ) : 0≤M.anchorRate p t := M.E.rate_nn _
theorem edge_cost :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→∀ A:Flux,∀ e:ℝ,∀ i:Bool,∀ x y:TwoBandPoint,
      ‖M.edgeValue p A e i x y‖≤C*M.anchorRate p y.1 := by
  obtain ⟨C,a,b⟩:=M.image_price
  refine ⟨|M.g| * C,by positivity,fun p h A e i x y=>?_⟩
  rw [edgeValue,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    ((M.timeSlots.bareSlot_le ..).trans (M.timeSlots.bareDecay_range ..).2)).trans ?_
  unfold stepSpace
  split
  · rename_i u
    rw [mul_assoc]
    exact (M.images_abs ..).trans (mul_le_mul_of_nonneg_left
      (b _ ⟨p.property _ (M.clip_in _),h _ (M.clip_in _)⟩ _ u.1 _ u.2) (abs_nonneg _))
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (M.anchor_nn ..)

theorem bounded_edge (hp:M.inside p) (i:Bool) :
    ∃ C:ℝ,0≤C ∧ ∀ x y:TwoBandPoint,‖M.edgeValue p A e i x y‖≤C := by
  obtain ⟨C,a,b⟩:=M.edge_cost
  obtain ⟨D,d⟩:=isCompact_Icc.bddAbove_image (M.E.rate_c p)
  refine ⟨C*max 0 D,by positivity,fun x y=>(b p hp A e i x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((d (mem_image_of_mem _ (M.clip_in _))).trans (le_max_right ..)) a

def slabHop (hp:M.inside p) (i:Bool) : Bounded TwoBandPoint where
  val:=M.edgeValue p A e i
  measurable:=M.edge_m (p:=fun _=>p) measurable_const (constant_flux A) measurable_const
    i measurable_fst measurable_snd
  bound:=(M.bounded_edge p A e hp i).choose
  nonneg:=(M.bounded_edge p A e hp i).choose_spec.1
  bounded:=(M.bounded_edge p A e hp i).choose_spec.2

end Model

end UV.OpticalMoment
