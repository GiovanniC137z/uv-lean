import UV.CriticalWilsonLogGram
import UV.CriticalWilsonLogPairing
import UV.CriticalWilsonLogBasis
import UV.CriticalWilsonLogRatio

/-! The summed spectral deficit is the same Q whose derivative is taken. A possible kernel contributes zero to both sums. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


open UV.HeatLinkDeterminant
variable [DecidableEq I] {a : HSKernel I}

theorem Skew.product {J : Type} (h : Skew a) (d : HilbertBasis J ℂ (H I))
    (e : ∀ j, X a (d j) = ((‖op a (d j)‖^2:ℝ):ℂ) • d j) :
    HasProd (fun j => 1+‖op a (d j)‖^2) (‖hsDet a‖^2) := by
  classical
  have b := (basis_sq d a).summable
  rw [←h.vacuum,chiral_basis_independent (modeBasis I) d (op a) (columns a).summable b]
  exact singular_product d (op a) b e

theorem Skew.trace_log {J : Type} (h : Skew a) (d : HilbertBasis J ℂ (H I))
    (e : ∀ j, X a (d j) = ((‖op a (d j)‖^2:ℝ):ℂ) • d j) :
    HasSum (fun j => log (1+‖op a (d j)‖^2)) (2*log ‖hsDet a‖) := by
  have p : Tendsto (fun s : Finset J => ∏ j ∈ s, (1+‖op a (d j)‖^2)) atTop
      (𝓝 (‖hsDet a‖^2)) := h.product d e
  have g := p.log (pow_ne_zero _ (norm_ne_zero_iff.mpr h.ne))
  rw [Real.log_pow] at g
  push_cast at g
  apply g.congr
  intro s
  exact Real.log_prod _ _ (fun i _ => by positivity)

theorem Skew.spectral {J : Type} (h : Skew a) (d : HilbertBasis J ℂ (H I))
    (e : ∀ j, X a (d j) = ((‖op a (d j)‖^2:ℝ):ℂ) • d j) :
    HasSum (fun j => deficit (‖op a (d j)‖^2)) (Q a) :=
  (basis_sq d a).sub (h.trace_log d e)

theorem Skew.spectrum (h : Skew a) :
    ∃ (J : Type) (d : HilbertBasis J ℂ (H I)),
      (∀ j, X a (d j) = ((‖op a (d j)‖^2:ℝ):ℂ) • d j) ∧
      HasSum (fun j => ‖op a (d j)‖^2) (‖a‖^2) ∧
      HasSum (fun j => deficit (‖op a (d j)‖^2)) (Q a) := by
  obtain ⟨J,d,e⟩ := singular_basis (modeBasis I) (op a) (columns a).summable
  exact ⟨J,d,e,basis_sq d a,h.spectral d e⟩


end UV.CriticalWilson.LogDeficit
