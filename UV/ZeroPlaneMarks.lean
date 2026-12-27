import UV.ZeroMarkedColumn
import UV.HeatLinkSourceMatrix

/-! A finite trigonometric readout realizes the same straight Wilson
phase. This comparison uses the positive character on each incoming
mode and allows repeated directions and momenta. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.RelativeSoft UV.RelativeSoft.Chord UV.BoundedHop
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Classical
namespace UV.CellSpectrum

set_option maxHeartbeats 1500000

open private assigned_integrable from UV.HeatLinkSourceJets

local notation "V" => OSFourSpace

variable {I : Type} [Fintype I] {b : NormalReciprocalBasis}
    (F : UV.BoundedHop.Field) (u : I → UnitVector V)
    (p : I → NormalReciprocalLattice b) (a : I → ℂ)

def PlaneField : Prop :=
  ∀ x z : V, (⟪z,F.A x⟫:ℂ) =
    ∑ j, a j * (⟪z,(u j).val⟫:ℂ) * phase (p j) x

variable (h : PlaneField F u p a)

include h in
theorem plane_line (x z : V) :
    (line F.A x z:ℂ)*Complex.I = ∑ i, a i * chordLeg (u i) (p i) x z := by
  unfold line chordLeg
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_complex_ofReal]
  have he (t : ℝ) := h (x+t • z) z
  simp_rw [he]
  rw [integral_finset_sum,Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    ring
  · intro j _
    exact ((by unfold phase; fun_prop : Continuous
      (fun t : ℝ => a j * (⟪z,(u j).val⟫:ℂ) * phase (p j) (x+t • z))).integrableOn_Icc
      (μ:=volume)).mono_set Set.Ioc_subset_Icc_self

include h in
theorem plane_mark (x z : V) (σ : ℝ) (n : ℕ) (i j : Fin 4) :
    marked n σ 0 F.A x z i j = iteratedDeriv n
      (planeWilson u (fun j => (p j:V)) a x z) 0 * spinKernel σ z i j := by
  unfold marked liftedEntry chordPhase planeWilson
  rw [exponential_jet,plane_line F u p a h]
  simp

variable {σ : ℝ} (hs : 0 < σ)

include hs in
theorem plane_integrable (k x : V) (n : ℕ) :
    Integrable (fun z => (phase k (x+z)*iteratedDeriv n
      (planeWilson u (fun j => (p j:V)) a x z) 0) • spinKernel σ z) := by
  simp_rw [planeWilson_marks,Finset.mul_sum,Finset.sum_smul]
  apply integrable_finset_sum
  intro s _
  have hi := (assigned_integrable hs (u ∘ s) (fun j => (p (s j):V)) k x).smul
    (∏ j,a (s j))
  refine hi.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.smul_apply,smul_smul,Function.comp_apply]
  rw [mul_left_comm]

include hs h in
theorem plane_mark_read (k : NormalReciprocalLattice b) (x : V) (n : ℕ) (i j : Fin 4) :
    phase k x * fourierMark n σ 0 F.A x k i j =
      ∑ l ∈ Finset.univ.image (frequency p k : (Fin n → I) → _),
        phase l x * hop σ u p a n l k i j := by
  let L : DiracMatrix →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have H := L.toContinuousLinearMap.integral_comp_comm (plane_integrable u p a hs k x n)
  rw [hop_fourier hs] at H
  have hr : (∑ l ∈ Finset.univ.image (frequency p k : (Fin n → I) → _),
        phase l x * hop σ u p a n l k i j) =
      L.toContinuousLinearMap (∑ l ∈ Finset.univ.image (frequency p k : (Fin n → I) → _),
        phase l x • hop σ u p a n l k) := by
    rw [map_sum]
    rfl
  rw [hr,← H,fourierMark,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change phase k x * (phase k z * marked n σ 0 F.A x z i j) =
    (phase k (x+z)*iteratedDeriv n (planeWilson u (fun j => (p j:V)) a x z) 0) *
    spinKernel σ z i j
  rw [plane_mark F u p a h,plane_character_add_position]
  ring

end UV.CellSpectrum