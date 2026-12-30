import UV.CriticalWilsonMixedNormCost
import UV.CriticalWilsonMixedNormFamily

/-! All positive charge derivative orders, with the exact σ and r powers and a common upper envelope for the entire real line of charge values. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
open UV.RelativeSpectrum UV.CellSpectrum
local notation "I₀" => HalfIndex ⊕ HalfIndex
variable (m : ℝ)

def quantity (D : ChordFrame) (m s r σ : ℝ) (k : ℕ) (X : Sample) :=
  ‖(m:ℂ)⁻¹‖ₑ * major D (marks D s r σ k) X

theorem charge_dom (k : ℕ) (e : ℝ) (X : Sample) :
    ‖iteratedDeriv k (M D hr hs s m X 0) e‖ₑ ≤ quantity D m s r σ k X := by
  rw [M_jets,M,hop,jetTable,quantity]
  apply enorm_smul_le.trans
  exact mul_le_mul_left' (table_dom D X _ (dominate D hs s k e X hr)) _

theorem quantity_bound (k : ℕ) (hk : 1 ≤ k) (h : 2≤p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r σ : ℝ}, 0<r → r≤1 → 0<σ → σ≤1 →
      Cap μ₄ p (quantity D m s r σ k) (ENNReal.ofReal (C*σ^k/σ^3/r^k)) := by
  obtain ⟨C,n,b⟩ := major_bound D
  have j := mark_nn D s (p:=p) k
  refine ⟨‖(m:ℂ)⁻¹‖*C*markPrice D s k p, by positivity,?_⟩
  intro r σ hr r1 hs h1
  have c := marked_cap D hr r1 hs s (p:=p) (by linarith) k hk
  have ep : 0≤p := by linarith
  apply ((b hs h1 h (by positivity) c).mul ‖(m:ℂ)⁻¹‖ₑ ep).upper _ ep
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (norm_nonneg _)]
  exact le_of_eq (by congr 1;ring)

theorem Cap.norm {E : Type} [NormedAddCommGroup E] {v : Sample → E}
    {C : ℝ} (h : Cap μ₄ p (fun X => ‖v X‖ₑ) (ENNReal.ofReal C)) (ep : 0 < p) :
    eLpNorm v (ENNReal.ofReal p) μ₄ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr ep)
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ep.le]
  exact h.root ep

theorem averaged_charges (k : ℕ) (hk : 1 ≤ k) (h : 2≤p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r σ : ℝ} (hr : 0<r), r≤1 → ∀ (hs : 0<σ), σ≤1 → ∀ e : ℝ,
      let g := fun X => iteratedDeriv k (M D hr hs s m X 0) e
      MemLp g (ENNReal.ofReal p) μ₄ ∧
      eLpNorm g (ENNReal.ofReal p) μ₄ ≤ ENNReal.ofReal (C*σ^k/σ^3/r^k) := by
  obtain ⟨C,n,b⟩ := quantity_bound D s m k hk h
  refine ⟨C,n,?_⟩
  intro r σ hr r1 hs h1 e g
  have ep : 0 < p := by linarith
  have a : StronglyMeasurable g := by
    simpa only [g,M_jets] using M_meas D hr hs s m k e
  have q := Cap.norm (v:=g) ((b hr r1 hs h1).dom a.enorm (charge_dom D hr hs s m k e) ep.le) ep
  exact ⟨⟨a.aestronglyMeasurable,lt_of_le_of_lt q ENNReal.ofReal_lt_top⟩,q⟩


end UV.CriticalWilson.MixedNorm
