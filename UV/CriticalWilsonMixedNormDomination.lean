import UV.CriticalWilsonMixedNormCells

/-! Dominate the entire Hilbert–Schmidt matrix by the same periodized envelope, including both spin indices. The scalar inequality is uniform over the family of kernels. -/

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
variable {f : Sample → V → V → ℝ≥0∞} {P : ℝ}

open UV.CellSpectrum
open private pair_integral from UV.CriticalWilsonSpin

def major (D : ChordFrame) (f : Sample → V → V → ℝ≥0∞) (X : Sample) :=
  (16*solid D f X)^((2:ℝ)⁻¹)

theorem major_sq (X : Sample) : (major D f X)^2 = 16*solid D f X := by
  rw [major,←ENNReal.rpow_two,ENNReal.rpow_inv_rpow (by norm_num)]

theorem table_dom (X : Sample) (K : SlabKernel.Bounded SpinPoint)
    (h : ∀ x y, ‖K.val x y‖ₑ ≤ spread D f X x.1 y.1) :
    ‖table (spinVolume D.basis) (blockBasis D) K‖ₑ ≤ major D f X := by
  apply (ENNReal.rpow_le_rpow_iff (show (0:ℝ) < 2 by norm_num)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,major_sq,←ofReal_norm_eq_enorm,
    ←ENNReal.ofReal_pow (norm_nonneg _),table_sq,columns_cost,
    pair_integral D.basis (K.measurable.enorm.pow_const 2),solid]
  have u (x y : V) : (∑ i : Fin 4, ∑ j : Fin 4, ‖K.val (x,i) (y,j)‖ₑ^2)
      ≤ 16 * (spread D f X x y)^2 := by
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      pow_le_pow_left' (h (x,i) (y,j)) 2))).trans_eq
    simp
    ring
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono (u x)

theorem major_bound (D : ChordFrame) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, 0<σ → σ≤1 → ∀ {p P : ℝ}, 2≤p → 0≤P →
    ∀ {f}, LiftCap p σ (ENNReal.ofReal P) f →
      Cap μ₄ p (major D f) (ENNReal.ofReal (C*P/σ^3)) := by
  obtain ⟨C,n,z⟩ := solid_bound D
  refine ⟨4*C, by positivity, ?_⟩
  intro σ hs h1 p P hp np f a
  let t := p/2
  have et : 1 ≤ t := by unfold t; linarith
  have e : p = 2*t := by unfold t;ring
  rw [e] at a ⊢
  have sa := z hs h1 et np a
  have m : Measurable (major D f) :=
    (measurable_const.mul sa.meas).pow_const _
  apply Cap.of_two _ m
  simp_rw [major_sq]
  apply (sa.mul 16 (by linarith)).upper _ (by linarith)
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_ofNat (n:=16),
    ←ENNReal.ofReal_mul (by norm_num)]
  exact le_of_eq (by congr 1;ring)


end UV.CriticalWilson.MixedNorm
