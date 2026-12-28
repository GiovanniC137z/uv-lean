import UV.ZeroFractionLaws

/-! At an axial external transfer retain both charged endpoints and center each single mark. The two-slot contact stays at the original momentum. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace ContDiff
namespace UV.ThermalTrace

local instance instZeroOrientedChordMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroOrientedChordBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

local notation "V" => OSFourSpace

set_option maxHeartbeats 1800000

local notation "W" => EuclideanPlaneMomentum
local notation "E" => heatSectorCoordinates
local notation "u₁" => softLongitudinal.val
local notation "u₂" => softTransverse.val

local instance instZeroOrientedChordMeasurableSpaceEuclideanPlaneMomentum : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance instZeroOrientedChordBorelSpaceEuclideanPlaneMomentum : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

variable {σ : ℝ} (hs : 0 < σ) (k : W) (t : ℝ)

def path {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) :=
  c + ∑ i, x i * a i

theorem axial_chord (σ : ℝ) {n : ℕ} (c : ℝ) (a : Fin (n+1) → ℝ) (r : ℝ) :
    (transferVertex softTransverse c a (E (t • u₁))).contact σ (E (k+r • u₁)) =
      ∫ x, spinLift (heatWidthLocal σ (n+1) k (r + path c a x * t)) ∂twoBandPathFractions (n+1) := by
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [←width_local_mark]
  have he : E (k+(r+path c a x*t) • u₁) =
      E (k+r • u₁) + chordShift (c • E (t • u₁)) (fun i => a i • E (t • u₁)) x := by
    simp only [chordShift,path,add_mul,Finset.sum_mul,add_smul,mul_smul,map_add,
      map_smul,Finset.sum_smul,map_sum,add_assoc]
  rw [he]
  rfl

include hs

theorem axial_forward :
    (transferVertex softTransverse 0 (fun _ : Fin 1 => 1) (E (t • u₁))).contact σ
      (E (k+(-t/2) • u₁)) = spinLift (heatWidthFirstChord σ k t) := by
  rw [axial_chord,←centered_lift hs,←forward_fraction]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have one (f : Fin (0+1) → ℝ) : ∑ i,f i = f 0 := Fin.sum_univ_one f
  simp only [path,one]
  rw [show -t/2+(0+x 0*1)*t = (x 0-1/2)*t by ring]

theorem axial_backward :
    (transferVertex softTransverse 1 (fun _ : Fin 1 => -1) (E (t • u₁))).contact σ
      (E (k+(-t/2) • u₁)) = spinLift (heatWidthFirstChord σ k t) := by
  rw [axial_chord,←centered_lift hs,←backward_fraction]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have one (f : Fin (0+1) → ℝ) : ∑ i,f i = f 0 := Fin.sum_univ_one f
  simp only [path,one]
  rw [show -t/2+(1+x 0*(-1))*t = (1/2-x 0)*t by ring]

theorem axial_twice :
    (transferVertex softTransverse 0 ![1,-1] (E (t • u₁))).contact σ (E k) =
      spinLift (heatWidthContactChord σ k t) := by
  have h := axial_chord k t σ 0 ![1,-1] 0
  simp only [zero_smul,add_zero,zero_add] at h
  rw [h,←difference_lift hs,←two_fractions]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [path,Fin.sum_univ_two,sub_eq_add_neg]

end UV.ThermalTrace