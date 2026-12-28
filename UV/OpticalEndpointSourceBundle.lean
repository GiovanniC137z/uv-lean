import UV.OpticalEndpointSourceReading

/-! Boundary factors at every measured transverse end. They are independent of the live slab time and hence can also be kept at a split end. -/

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
variable (M : Model)
open CircleClock RadialCut
variable {n : ℕ} (w : Bool)

def lineFactor (z : Photon) (a : Tip) := (M.adjust w z:ℂ)^(boundaryPower a)
theorem lineFactor_norm (z : Photon) (a : Tip) : ‖M.lineFactor w z a‖≤1 := by
  have h:=M.adjust_band w z
  rw [lineFactor,norm_pow,Complex.norm_real,Real.norm_of_nonneg h.1]
  exact pow_le_one₀ h.1 h.2.1

def bundleWeight (A : Bundle n) (z : Modes4 n) :=
  (A.ids.map fun i=>M.lineFactor w (z i).1 (A.tip i)).prod

theorem bundle_m (A : Bundle n) : Measurable (M.bundleWeight w A) := by
  rcases A with ⟨l,a⟩
  unfold bundleWeight
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    exact ((Complex.measurable_ofReal.comp ((M.adjust_m w).comp
      (measurable_pi_apply i).fst)).pow_const (boundaryPower (a i))).mul ih

theorem bundle_le (A : Bundle n) (z : Modes4 n) : ‖M.bundleWeight w A z‖≤1 := by
  rcases A with ⟨l,a⟩
  unfold bundleWeight
  induction l with
  | nil => exact norm_one.le
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul]
    exact mul_le_one₀ (M.lineFactor_norm w _ _) (norm_nonneg _) ih

def physicalEnd (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) (d : Tip) :=
  M.lineFactor w z.1 d*M.wideRead e p t z d

def boundaryFields (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :=
  (A.ids.map fun i=>M.physicalEnd w e p t (z i) (A.tip i)).prod

theorem boundary_fields (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :
    M.boundaryFields w e A p t z=M.bundleWeight w A z*M.fields e A p t z := by
  rcases A with ⟨l,a⟩
  simp only [boundaryFields,bundleWeight,fields,physicalEnd]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact mul_mul_mul_comm ..

theorem maxwell_bundle (A : Bundle n) (z : Modes4 n) : M.bundleWeight false A z=1 := by
  simp only [bundleWeight,lineFactor,(M.ordinary_line _).1,Complex.ofReal_one,one_pow,List.prod_map_one]

end Model

end UV.OpticalMoment
