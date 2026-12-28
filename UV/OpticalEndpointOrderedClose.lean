import UV.OpticalEndpointOrderedResolution

/-! A mode on the closing edge traverses the full time chain. The two spatial integrations remove the reciprocal cell normalization. -/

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
variable (p:M.Path) {P:Bounded TwoBandPoint} {k:Site} {A:Bounded ℝ}

theorem closeTone_i (P:Bounded TwoBandPoint) (k:Site) :
    Integrable (M.closeTone p P k) (M.boxLaw.prod M.boxLaw) := by
  obtain ⟨D,_,b⟩:=M.closeTone_cost p P
  exact Integrable.of_bound (M.closeTone_m p P k).aestronglyMeasurable (D k) (ae_of_all _ (b k))

theorem closeTone_row (e:M.transport k P A) (t:ℝ) (x:Spatial) (hx:x∈M.cell) :
    (∫ y,M.closeTone p P k ((t,x),y) ∂M.boxLaw)=
      (∫ s,A.val t s*(M.band p k true).val s t ∂M.slab)/(M.cellSize:ℂ) := by
  obtain ⟨D,_,b⟩:=M.closeTone_cost p P
  have i:Integrable (fun y=>M.closeTone p P k ((t,x),y)) M.boxLaw:=
    Integrable.of_bound ((M.closeTone_m p P k).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (D k)
      (ae_of_all _ fun y=>b k ((t,x),y))
  rw [integral_prod _ i,←integral_div]
  apply integral_congr_ae
  filter_upwards with s
  have r:M.placeWave k x*conj (M.placeWave k x)=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,M.placeWave_unit];norm_num
  unfold closeTone
  dsimp only
  rw [integral_mul_const,e t x hx s]
  rw [show A.val t s*M.placeWave k x*
      ((M.band p k true).val s t*conj (M.placeWave k x)/(M.cellSize:ℂ))=
      A.val t s*(M.band p k true).val s t/(M.cellSize:ℂ)*(M.placeWave k x*conj (M.placeWave k x))
      by ring,r,mul_one]

theorem closeTone_value (e:M.transport k P A) :
    (∫ q,M.closeTone p P k q ∂M.boxLaw.prod M.boxLaw)=
      ∫ t,∫ s,A.val t s*(M.band p k true).val s t ∂M.slab ∂M.slab := by
  have i:=M.closeTone_i p P k
  rw [integral_prod _ i,integral_prod _ i.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with t
  have r:(M.cellSize:ℂ)≠0:=Complex.ofReal_ne_zero.mpr M.cellSize_pos.ne'
  refine (integral_congr_ae ((ae_restrict_mem M.cell_m).mono fun x h=>M.closeTone_row p e t x h)).trans ?_
  rw [integral_const,M.cell_volume_eq,Complex.real_smul]
  field_simp

end Model

end UV.OpticalMoment
