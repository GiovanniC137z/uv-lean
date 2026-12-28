import UV.ZeroMagneticWaves
import UV.HeatLinkSourceMatrix
import UV.RelativeChordSoftGraph

/-! One- and two-slot assignments on the four signed waves of a spatial cosine. No coincident spatial or temporal mode is included. -/

noncomputable section
open Matrix Filter UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge UV.FurtherCurvatureShell UV.SectorPlane UV.RelativeSoft.FlatPhoton
open scoped Matrix.Norms.L2Operator Topology Classical
namespace UV.ThermalTrace

set_option maxHeartbeats 1800000
local notation "V" => OSFourSpace
variable {D : ChordFrame} (C : CarrierCircle D) (n : ℕ) (s : Bool)
  (u : ConeUnitDirection) (hu : C.u = lockedUnit u) {σ : ℝ} (hs : 0 < σ) (m : ℝ)
local notation "Γ" => NormalReciprocalLattice D.reciprocal

include hs in
theorem chord_form {b : NormalReciprocalBasis} {I : Type}
    (u : I → UnitVector V) (p : I → NormalReciprocalLattice b)
    (k : NormalReciprocalLattice b) {n : ℕ} (s : Fin n→I) : chord σ u p k s =
      contactAverage (twoBandPathFractions n) σ (u ∘ s) (chordShift 0 (fun j => -(p (s j):OSFourSpace)))
        (frequency p k s) := by
    have H := straight_chord_fourier hs (u ∘ s) (fun j => (p (s j):OSFourSpace)) k 0
    simpa only [chord,frequency,Function.comp_apply,zero_add,phase,inner_zero_left,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_smul,Submodule.coe_add,Submodule.coe_sum] using H

def oneChoice : Beam ≃ (Fin 1 → Beam) where
  toFun i _ := i
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun j => congrArg f (Fin.eq_zero j).symm

def twoChoices : Beam × Beam ≃ (Fin 2 → Beam) where
  toFun i := ![i.1,i.2]
  invFun f := (f 0,f 1)
  left_inv _ := rfl
  right_inv f := by funext j; fin_cases j <;> rfl

theorem step_sum (k j : Γ) (σ : ℝ) :
    hop σ (fun _ => C.u) (beams C n) (weights s) 1 k j =
      ∑ i : Beam, if j + beams C n i = k then
        weights s i • chord σ (fun _ => C.u) (beams C n) j (oneChoice i) else 0 := by
  rw [hop,←oneChoice.sum_comp]
  simp only [frequency,Fin.sum_univ_one,Fin.prod_univ_one]
  rfl

theorem diagonal_sum (k : Γ) (σ : ℝ) :
    hop σ (fun _ => C.u) (beams C n) (weights s) 2 k k =
      ∑ i : Beam, (1/4:ℂ) • chord σ (fun _ => C.u) (beams C n) k
        (twoChoices (opposite i,i)) := by
  rw [hop,←twoChoices.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Beam) : frequency (beams C n) k (twoChoices (j,i)) = k ↔ j = opposite i := by
    rw [frequency,Fin.sum_univ_two]
    change k + (beams C n j + beams C n i) = k ↔ _
    rw [add_eq_left,add_eq_zero_iff_eq_neg,←beams_opposite]
    exact (beams_injective C n).eq_iff
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.prod_univ_two]
  congr 1
  exact (mul_comm _ _).trans (weights_pair s i)

theorem allowed (k j : Γ) (σ : ℝ) (hn : ¬ ∃ i, k + beams C n i = j) :
    hop σ (fun _ => C.u) (beams C n) (weights s) 1 j k = 0 := by
  rw [step_sum]
  exact Finset.sum_eq_zero fun i _ => if_neg (fun h => hn ⟨i,h⟩)

theorem one_wave (k : Γ) (σ : ℝ) (i : Beam) :
    hop σ (fun _ => C.u) (beams C n) (weights s) 1 (k + beams C n i) k =
      weights s i • chord σ (fun _ => C.u) (beams C n) k (oneChoice i) := by
  rw [step_sum]
  simp only [add_right_inj,(beams_injective C n).eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

end UV.ThermalTrace