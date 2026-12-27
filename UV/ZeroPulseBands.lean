import UV.ZeroPulseLeg

/-! Extraction of both output characters from the lifted
amplitude. Their coefficients use the original spin kernel and
the original positive measure on the Wilson fraction. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable {σ : ℝ} (hs : 0 < σ) (u : UnitVector V) (p q x : V)

variable {A : V → V} {c : ℝ} (ha : ∀ y, A y = (c*cos ⟪p,y⟫) • u.val)
  (hq : ⟪q,u.val⟫ = 0) (hp : ⟪p,u.val⟫ = 0)

def band (σ : ℝ) (p q x : V) :=
  phase p x * (transverseAverage σ q p : ℂ) +
  phase (-p) x * (transverseAverage σ q (-p) : ℂ)

include hs ha hq hp

theorem band_entry (i j : Fin 4) :
    fourierMark 1 σ 0 A x q i j =
      ((c:ℂ)/2) * band σ p q x * compressedCliffordVertex u.val i j := by
  let L : DiracMatrix →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h : phase q x * fourierMark 1 σ 0 A x q i j =
      L.toContinuousLinearMap (∫ z, ((c:ℂ)/2) •
        (singleLeg u p q x σ z + singleLeg u (-p) q x σ z)) := by
    have hi : Integrable (fun z => ((c:ℂ)/2) •
        (singleLeg u p q x σ z + singleLeg u (-p) q x σ z)) :=
      ((leg_integrable hs u p q x).add (leg_integrable hs u (-p) q x)).smul ((c:ℂ)/2)
    rw [←L.toContinuousLinearMap.integral_comp_comm hi,
      fourierMark,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    change phase q x * (phase q z * marked 1 σ 0 A x z i j) =
      ((c:ℂ)/2) * (phase q (x+z) * chordLeg u p x z * spinKernel σ z i j +
        phase q (x+z) * chordLeg u (-p) x z * spinKernel σ z i j)
    simp only [marked,pow_one,liftedEntry,cosine_line u p x ha,chordPhase,
      zero_mul,Complex.ofReal_zero,Complex.exp_zero,plane_character_add_position]
    ring
  rw [integral_smul,integral_add (leg_integrable hs u p q x) (leg_integrable hs u (-p) q x),
    leg_transform hs u p q x hq hp,leg_transform hs u (-p) q x hq (by rw [inner_neg_left,hp,neg_zero]),
    ←Complex.coe_smul,←Complex.coe_smul,plane_character_add q p,plane_character_add q (-p),
    map_smul,map_add,map_smul,map_smul,map_smul,map_smul] at h
  apply mul_left_cancel₀ (show phase q x ≠ 0 from Complex.exp_ne_zero _)
  rw [h]
  change (c:ℂ)/2 * (phase q x * phase p x * ((transverseAverage σ q p:ℂ) *
    compressedCliffordVertex u.val i j) + phase q x * phase (-p) x *
    ((transverseAverage σ q (-p):ℂ) * compressedCliffordVertex u.val i j)) = _
  unfold band
  ring

omit hs ha hq hp in
theorem transverse_row :
    compressedCliffordVertex (osAxis 1).val 0 0 +
      compressedCliffordVertex (osAxis 1).val 0 2 = 1 := by
  change (Complex.I • diracSlash (EuclideanSpace.single 1 (1:ℝ))) 0 0 +
    (Complex.I • diracSlash (EuclideanSpace.single 1 (1:ℝ))) 0 2 = _
  rw [diracSlash_single]
  simp [euclideanGamma]

end UV.RelativeSpectrum