import UV.CriticalWilsonMixedNormParseval

/-! The exact Fourier ball and the unsuppressed trace outside it. The comparison projection occurs only in the estimate. -/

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
open UV.CellSpectrum
local notation "Idx" => HalfIndex ⊕ HalfIndex
variable {D : ChordFrame} (p : Point D) (e m : ℝ) (i : Fin 4) (S : Finset Idx)

def highTrace (S : Finset Idx) :=
  ∑' j : ↥((↑S : Set Idx)ᶜ), flow p e m j.val

theorem decomposition : low (hop D p.hs p.F m 0 e).2 S + highTrace p e m S =
    ‖(hop D p.hs p.F m 0 e).2‖^2 :=
  ((mass_total (hop D p.hs p.F m 0 e).2).summable.sum_add_tsum_compl (s:=S)).trans (mass_total _).tsum_eq

theorem spectrum (D : ChordFrame) {L : ℝ} (h : 1 ≤ L) :
    ∃ S : Finset Idx, (∀ j, j∈S ↔ ‖momentum D j‖ ≤ L) ∧
      (S.card:ℝ) ≤ 16*rankPrice D*L^4 := by
  obtain ⟨q,n,v⟩ := rank D (R:=2*L) (by linarith)
  refine ⟨q.filter (fun j => ‖momentum D j‖ ≤ L),?_,?_⟩
  · intro j
    rw [Finset.mem_filter,and_iff_right_iff_imp]
    intro a
    by_contra c
    linarith only [v j c,a,h]
  · have u : ((q.filter fun j => ‖momentum D j‖ ≤ L).card:ℝ) ≤ q.card :=
      by exact_mod_cast Finset.card_filter_le q _
    exact (u.trans n).trans_eq (by ring)

theorem weighted_real {Y : ℝ} (h : gradientSquare D p.σ e p.F.A ≤ ENNReal.ofReal Y^2) :
    (∑ j∈S, ‖momentum D j‖^2*flow p e m j) ≤ (m⁻¹)^2*Y^2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  apply (weighted_columns p e m S).trans
  apply (mul_le_mul_left' h _).trans
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,←inv_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]
  by_cases v : 0 ≤ Y
  · rw [←ENNReal.ofReal_pow v]
  rw [ENNReal.ofReal_of_nonpos (not_le.mp v).le]
  simp

theorem outside {Y L : ℝ} (b : gradientSquare D p.σ e p.F.A ≤ ENNReal.ofReal Y^2)
    (t : 0 < L) (r : ∀ j ∉ S, L ≤ ‖momentum D j‖) :
    highTrace p e m S ≤ (m⁻¹)^2 * (L⁻¹)^2 * Y^2 := by
  have h : ‖(hop D p.hs p.F m 0 e).2‖^2 ≤ low (hop D p.hs p.F m 0 e).2 S +
      (m⁻¹)^2 * (L⁻¹)^2 * Y^2 := by
    apply le_of_tendsto (mass_total _)
    filter_upwards [eventually_ge_atTop S] with s hs
    rw [←Finset.sum_sdiff hs,add_comm]
    apply add_le_add le_rfl
    rw [inv_pow L,mul_right_comm,←div_eq_mul_inv,le_div_iff₀ (by positivity),Finset.sum_mul]
    apply le_trans _ (weighted_real p e m (s \ S) b)
    apply Finset.sum_le_sum
    intro j hj
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.le
      (r j (Finset.mem_sdiff.mp hj).2) 2) (mass_nn _ _)
  rw [←decomposition p e m S] at h
  exact le_of_add_le_add_left h


end UV.CriticalWilson.MixedNorm
