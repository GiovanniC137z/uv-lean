import UV.OpticalEndpointOrderedSeries
import UV.OpticalEndpointOrderedSew

/-! Resolve just the closing step of a zero-charge trace into its modes. The bound by a summable series here is for a fixed path, prior to the moving-depth estimate. -/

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


open SlabKernel SlabOrder
variable (p:M.Path)
theorem lapse_floor : ∃ w,0<w ∧ ∀ t,w≤M.lapseAt p t := by
  have b:Continuous (fun t=>M.spread (p.val t)) :=
    continuous_const.mul (M.pulse_cont.comp p.val.continuous)
  obtain ⟨a,h,e⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr M.ht.le) b.continuousOn
  exact ⟨M.spread (p.val a),M.spread_pos (p.property a h),fun t=>e (M.clip_in t)⟩

def closeTone (P:Bounded TwoBandPoint) (k:Site) (q:TwoBandPoint × TwoBandPoint) :=
  P.val q.1 q.2 * M.placeWave k q.2.2 *
    ((M.band p k true).val q.2.1 q.1.1 * conj (M.placeWave k q.1.2)/(M.cellSize:ℂ))

theorem closeTone_m (P:Bounded TwoBandPoint) (k:Site) : Measurable (M.closeTone p P k) :=
  (P.measurable.mul ((M.placeWave_c k).measurable.comp measurable_snd.snd)).mul
    ((((M.band p k true).measurable.comp (measurable_snd.fst.prodMk measurable_fst.fst)).mul
    (continuous_star.measurable.comp ((M.placeWave_c k).measurable.comp measurable_fst.snd))).div_const _)

theorem closeTone_cost (P:Bounded TwoBandPoint) :
    ∃ D:Site→ℝ,Summable D ∧ ∀ k q,‖M.closeTone p P k q‖≤D k := by
  obtain ⟨w,h,b⟩:=M.lapse_floor p
  refine ⟨_,((((M.gauss_sum h).mul_left |M.g|).div_const M.cellSize).mul_left P.bound),
    fun k q=>?_⟩
  have c:=M.cellSize_pos
  simp only [closeTone,norm_mul,M.placeWave_unit,mul_one,norm_div,RCLike.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg M.cellSize_pos.le]
  refine mul_le_mul (P.bounded ..) ?_ (by positivity) P.nonneg
  apply div_le_div_of_nonneg_right _ M.cellSize_pos.le
  change ‖M.directSlot true q.2.1 q.1.1*M.fixedSymbol p k q.1.1‖≤_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((M.timeSlots.bareSlot_le ..).trans
    (M.timeSlots.bareDecay_range ..).2)).trans ?_
  rw [fixedSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    modeGauss,Real.norm_of_nonneg (exp_nonneg _),modeGauss]
  gcongr
  exact b _

theorem closeTone_sum (P:Bounded TwoBandPoint) (hp:M.inside p) (x y:TwoBandPoint)
    (hx:x.2∈M.cell) (hy:y.2∈M.cell) :
    HasSum (fun k=>M.closeTone p P k (x,y))
      (P.val x y*(M.slabHop p noField 0 hp true).val y x) := by
  have h:=(M.dual_heat (M.lapseAt_pos p x.1) y.2 x.2).mul_left
    (P.val x y*M.directSlot true y.1 x.1*(M.g:ℂ)/(M.cellSize:ℂ))
  have t:(M.cellSize:ℂ)≠0:=Complex.ofReal_ne_zero.mpr M.cellSize_pos.ne'
  simp only [slabHop,edgeValue,stepSpace,if_pos (And.intro hy hx),M.image_empty]
  rw [show P.val x y*M.directSlot true y.1 x.1*↑M.g/↑M.cellSize*
      ((M.cellSize:ℂ)*↑(M.images (M.lapseAt p x.1) y.2 x.2))=
      P.val x y * (M.directSlot true y.1 x.1 *
        (↑M.g * ↑(M.images (M.lapseAt p x.1) y.2 x.2))) by field_simp] at h
  refine h.congr_fun ?_
  intro k
  simp only [closeTone,band,fixedSymbol]
  ring

end Model

end UV.OpticalMoment
