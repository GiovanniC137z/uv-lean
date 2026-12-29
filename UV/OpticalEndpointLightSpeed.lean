import UV.OpticalEndpointLightSumRule
import UV.OpticalEndpointLightJensen

/-! The squared-frequency law of an actual normalized eigenvector at the bottom. Its mass and first moment are identities for the same interacting mode. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)
variable [CompleteSpace V] [CompleteSpace Z]
open Resolution
variable {μ:ℝ} {x:M.D} (h:M.Wave μ x) (t:‖M.base x‖=1)
variable (f:M.Bottom μ)
open UV.RadialPhoton

def gap2 (μ:ℝ) (i:M.Modes):=M.freq μ i^2
def law (μ:ℝ) (x:M.D):=Atoms.law (M.gap2 μ) (M.mass μ x)

include h f
theorem above (i:M.Modes) (p:M.mass μ x i≠0):M.k^2≤M.gap2 μ i:=by
  apply pow_le_pow_left₀ M.pos.le
  by_contra! z
  exact p (by simp [mass,intensity,M.threshold f h i z])
include t
theorem sandwich {b:ℝ} (p:M.k^2+4*M.k*‖M.read x‖^2≤b):
    PhotonSandwich (M.law μ x) (M.k^2) b:=by
  have l:=M.pos
  exact Atoms.sandwich _ _ (M.mass_nn f h) (M.unit_mass h t) (M.above h f)
    (sq_nonneg _) (le_trans (by positivity) p) (M.mean h t) p

theorem unit_speed {e R:ℝ} (a:4*‖M.read x‖^2≤e^2*M.k*depthDelta R M.k)
    {ε:ℝ} (p:0<ε):
    let ρ:=M.law μ x
    PhotonSandwich ρ (M.k^2) ((1+e^2*depthDelta R M.k)*M.k^2) ∧
    (∀ᵐ s ∂ρ,0≤s) ∧ (∀ z:ℝ,0<z→Integrable (fun s=>(z+s)⁻¹) ρ) ∧
    ρ univ=1 ∧ ρ.real {s|ε≤|s/M.k^2-1|}≤(2+ε)*e^2*depthDelta R M.k/ε^2:=by
  intro ρ
  have k:=M.pos
  have n:∀ᵐ s ∂ρ,0≤s:=(Atoms.above (M.gap2 μ) _ (M.above h f)).mono
    fun _ v=>(sq_nonneg _).trans v
  have i:=Atoms.inverse_i _ _ (M.mass_nn f h) (M.unit_mass h t) (M.above h f) (sq_nonneg _)
  have v:PhotonSandwich ρ (M.k^2) ((1+e^2*depthDelta R M.k)*M.k^2):=
    M.sandwich h t f (by linarith only [mul_le_mul_of_nonneg_left a k.le])
  exact ⟨v,n,i,radial_photon_unit_speed ρ k n i v p⟩

end Mode

end UV.RadialLight
