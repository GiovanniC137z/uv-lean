import UV.ExchangeDepthOrigin

/-! The three ordered gaps and three independent spatial lifts have dimensions three and nine. Keep the actual cell and winding count. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped Pointwise
open Module
variable {L : ℝ}

def gapSet (ρ : ℝ) : Set Gaps := Set.pi univ (fun _ => Ioc (ρ^8) (2*ρ^8))
def shapeSet (ρ : ℝ) : Set ExchangeShape := √ρ • exchangeWindow
def crossMarksLaw (L : ℝ) : Measure CrossMarks :=
  Measure.count.prod ((returnCellLaw (2*π/L)).prod volume)
def fullLaw (hT : 0<T) (L : ℝ) : Measure (Cross T) :=
  (originLaw hT).prod (volume.prod (crossMarksLaw L))
def crossLaw (hT : 0<T) (L : ℝ) := (fullLaw hT L).restrict (ordered T)

instance origin_sigma (hT : 0<T) : SigmaFinite (originLaw hT) := by
  haveI := neutral_continuous_radial_probability hT
  unfold originLaw
  infer_instance

instance exchange_shape_sigma : SigmaFinite (volume : Measure ExchangeShape) := by
  change SigmaFinite (Measure.pi (fun _ : Fin 3 => (volume : Measure Spatial)))
  infer_instance

instance marks_sigma (L : ℝ) : SigmaFinite (crossMarksLaw L) := by
  unfold crossMarksLaw
  infer_instance

instance full_sigma (hT : 0<T) (L : ℝ) : SigmaFinite (fullLaw hT L) := by
  unfold fullLaw
  infer_instance

theorem shape_meas {ρ : ℝ} (p : 0<ρ) : MeasurableSet (shapeSet ρ) := by
  have e : shapeSet ρ = (fun y : ExchangeShape => (√ρ)⁻¹ • y) ⁻¹' exchangeWindow := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      change (√ρ)⁻¹ • (√ρ • u) ∈ exchangeWindow
      rwa [inv_smul_smul₀ (sqrt_pos.mpr p).ne']
    · intro h
      exact ⟨_,h,smul_inv_smul₀ (sqrt_pos.mpr p).ne' _⟩
  rw [e]
  exact exchange_window_positive.1.measurableSet.preimage (by fun_prop)

theorem shape_volume (ρ : ℝ) :
    volume (shapeSet ρ)=ENNReal.ofReal ((√ρ)^9)*volume exchangeWindow := by
  have f : finrank ℝ ExchangeShape = 9 := by
    rw [show finrank ℝ ExchangeShape = ∑ _ : Fin 3,finrank ℝ Spatial from
      Module.finrank_pi_fintype ℝ (M:=fun _ : Fin 3 => Spatial)]
    norm_num [Spatial,finrank_euclideanSpace_fin]
  rw [shapeSet,Measure.addHaar_smul_of_nonneg volume (sqrt_nonneg ρ),f]

theorem gaps_meas (ρ : ℝ) : MeasurableSet (gapSet ρ) :=
  MeasurableSet.pi (Set.countable_univ) fun _ _ => measurableSet_Ioc

theorem gaps_volume (ρ : ℝ) : volume (gapSet ρ)=ENNReal.ofReal (ρ^24) := by
  rw [gapSet,volume_pi_pi]
  simp only [Real.volume_Ioc,show 2*ρ^8-ρ^8=ρ^8 by ring,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,←ENNReal.ofReal_pow (by positivity : 0≤ρ^8),←pow_mul]

theorem base_cell (hL : 0<L) : exchangeBaseWindow L ⊆ returnCell (2*π/L) := by
  intro x hx i
  have a : |x i| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x i)
  have b := abs_lt.mp (a.trans_lt hx.1)
  rw [show π/(2*π/L)=L/2 by field_simp]
  exact ⟨by linarith,by linarith⟩

def patchMark (L ρ : ℝ) : Set CrossMarks :=
  ({0} : Set OrderedHopWinding) ×ˢ (exchangeBaseWindow L ×ˢ shapeSet ρ)

theorem patchMark_meas (hL : 0<L) {ρ : ℝ} (p : 0<ρ) : MeasurableSet (patchMark L ρ) :=
  (measurableSet_singleton _).prod ((exchange_base_positive hL).1.measurableSet.prod (shape_meas p))

theorem patch_volume (hL : 0<L) (ρ : ℝ) :
    crossMarksLaw L (patchMark L ρ)=volume (exchangeBaseWindow L) *
      (ENNReal.ofReal ((√ρ)^9)*volume exchangeWindow) := by
  rw [crossMarksLaw,patchMark,Measure.prod_prod,Measure.prod_prod,returnCellLaw,
    Measure.restrict_apply (exchange_base_positive hL).1.measurableSet,inter_eq_left.mpr (base_cell hL),
    shape_volume,Measure.count_singleton,one_mul]

end UV.BandExchange
