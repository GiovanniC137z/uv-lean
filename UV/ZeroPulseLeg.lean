import UV.ZeroTransverseContact
import UV.ZeroRestRead
import UV.ContinueRelativeSpectralMark
import UV.HeatLinkSourceJets

/-! The two traveling components of a real cosine enter with
coefficient one half. Neither sign of the incoming carrier
shift changes this splitting. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable {σ : ℝ} (hs : 0 < σ) (u : UnitVector V) (p q x : V)

open private assigned_integrable from UV.HeatLinkSourceJets

theorem cosine_line {A : V → V} {c : ℝ}
    (ha : ∀ y, A y = (c*cos ⟪p,y⟫) • u.val) (z : V) :
    (line A x z:ℂ)*Complex.I =
      ((c:ℂ)/2) * (chordLeg u p x z + chordLeg u (-p) x z) := by
  have he (t : ℝ) :
      (⟪z,A (x+t • z)⟫:ℂ) = ((c:ℂ)/2)*(⟪z,u.val⟫:ℂ)*
        (phase p (x+t • z)+phase (-p) (x+t • z)) := by
    rw [ha,real_inner_smul_right,real_inner_comm _ p,Complex.ofReal_mul,Complex.ofReal_mul,
      spectral_real_cosine_split]
    simp only [phase,inner_neg_right,Complex.ofReal_neg,neg_mul]
    ring
  have hi (a : V) : IntegrableOn (fun t : ℝ => phase a (x+t • z)) (Set.Ioc 0 1) :=
    ((by unfold phase; fun_prop : Continuous (fun t : ℝ => phase a (x+t • z))).integrableOn_Icc
      (μ:=volume)).mono_set Set.Ioc_subset_Icc_self
  unfold line chordLeg
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_const_mul,integral_add (hi p) (hi (-p))]
  ring

def singleLeg (σ : ℝ) (z : V) : DiracMatrix :=
  (phase q (x+z)*chordLeg u p x z) • spinKernel σ z

include hs

theorem leg_integrable : Integrable (singleLeg u p q x σ) := by
  simpa only [Fin.prod_univ_one,singleLeg] using
    assigned_integrable hs (fun _ : Fin 1 => u) (fun _ => p) q x

theorem leg_transform (hq : ⟪q,u.val⟫ = 0) (hp : ⟪p,u.val⟫ = 0) :
    (∫ z, singleLeg u p q x σ z) =
      phase (q+p) x • (transverseAverage σ q p • compressedCliffordVertex u.val) := by
  rw [←transverse_average σ u q p hq hp]
  simpa only [Fin.sum_univ_one,Fin.prod_univ_one,singleLeg] using
    straight_chord_fourier hs (fun _ : Fin 1 => u) (fun _ => p) q x

end UV.RelativeSpectrum