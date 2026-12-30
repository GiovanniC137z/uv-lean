import UV.CriticalWilsonMixedNormMarked
import UV.ZeroHopField

/-! The actual mass-scaled operator matrix, its charge derivatives as Hilbert–Schmidt limits, and strong measurability of those derivatives. -/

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

def M (X : Sample) (k : ℕ) (e : ℝ) : HSKernel I₀ :=
  (hop D hs (baseField D hr s X) m k e).2

theorem M_entry (X : Sample) (e : ℝ) (i j : I₀) :
    matrixEntry (M D hr hs s m X 0 e) i j =
      inner ℂ (blockBasis D i) ((m:ℂ)⁻¹ • fullHop D.basis hs e (baseField D hr s X).ha
        (blockBasis D j)) := table_read _ _ _ _ _ _ _ _

theorem M_next (X : Sample) (k : ℕ) (e : ℝ) :
    HasDerivAt (M D hr hs s m X k) (M D hr hs s m X (k+1) e) e :=
  (ContinuousLinearMap.snd ℝ ℂ (HSKernel I₀)).hasFDerivAt.comp_hasDerivAt e
    (table_derivative D.basis hs (baseField D hr s X) (blockBasis D) m k e)

theorem M_jets (X : Sample) (k : ℕ) :
    iteratedDeriv k (M D hr hs s m X 0) = M D hr hs s m X k :=
  (iterated_family _ (M_next D hr hs s m X)).2 k

theorem M_meas (k : ℕ) (e : ℝ) : StronglyMeasurable (fun X => M D hr hs s m X k e) := by
  induction k generalizing e with
  | zero =>
    apply measurable_vector (modeBasis (I₀ × I₀))
    rintro ⟨i,j⟩
    simp_rw [← HilbertBasis.repr_apply_apply]
    change Measurable (fun X => matrixEntry (M D hr hs s m X 0 e) i j)
    simp_rw [M_entry]
    have hop := measurable_hop D (σ:=fun _ : Sample => σ) measurable_const (fun _ => hs)
      e (A:=fun X => field D s r X) (base_meas D hr s)
      (FlatPhoton.smooth D s hr) (FlatPhoton.periodic D s r)
    let f := fun T : SpinSpace D.basis →L[ℂ] SpinSpace D.basis =>
      inner ℂ (blockBasis D i) ((m:ℂ)⁻¹ • T (blockBasis D j))
    exact ((show Continuous f by unfold f;fun_prop).comp_stronglyMeasurable hop).measurable
  | succ k ih =>
    let t (n : ℕ) := ((n:ℝ)+1)⁻¹
    have l : Tendsto t atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop),?_⟩
      exact .of_forall fun n => (show t n ≠ 0 by dsimp [t]; positivity)
    apply stronglyMeasurable_of_tendsto atTop
      (fun n : ℕ => ((ih (e+t n)).sub (ih e)).const_smul (t n)⁻¹)
    exact tendsto_pi_nhds.mpr fun X => (M_next D hr hs s m X k e).tendsto_slope_zero.comp l


end UV.CriticalWilson.MixedNorm
