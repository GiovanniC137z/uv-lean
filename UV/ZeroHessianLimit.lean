import UV.ZeroMatrixPath
import UV.HeatLinkFixedSource

/-! The connected derivative of the same ordinary determinant is the limit of the finite spin traces. -/

noncomputable section
open Matrix Filter UV.MaxwellTranslation UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks
open UV.WilsonCharge UV.BoundedHop UV.FurtherCurvatureShell UV.SectorPlane UV.ChargeGrowth
open UV.HeatLinkMarks.ElectricOrders
open scoped Matrix.Norms.Frobenius Topology ContDiff
namespace UV.ThermalTrace

set_option maxHeartbeats 1800000
variable (D : ChordFrame) (q : Finset TorusMode) {σ m : ℝ} (hs : 0 < σ)
  (F : UV.BoundedHop.Field) (hp : LatticePeriodic D.basis F.A)
  (ha : ContDiff ℝ ∞ F.A) (hm : 0 < m)

include ha hp in
theorem derivative_limit (m : ℝ) (n : ℕ) :
    Tendsto (fun q : Finset TorusMode =>
      iteratedDeriv n (fun t => (spinMatrix D q hs F m t).det) 0) atTop
      (𝓝 (iteratedDeriv n (fun t => (scalarDet D hs F m t : ℂ)) 0)) := by
  let V := jetTable D.basis hs F (spinBasis D 4) m 0
  have hV : ContDiff ℝ ∞ V := (table_smooth D.basis hs F (spinBasis D 4) m).1
  have he : restoredHS ∘ V = fun t => (scalarDet D hs F m t : ℂ) :=
    funext (spin_table_value D hs F ha hp m)
  have eq (s : Finset TorusMode) : restoredCut (spinBox s) ∘ V =
      fun t => (spinMatrix D s hs F m t).det := by
    funext t
    have tr : (hsSection (spinBox s) (V t).2).trace = 0 := by
      simp [V,trace,Matrix.diag,hsSection,fourierSection,zero_diagonal D hs F hp m t]
    rw [Function.comp_apply,restoredCut,regularizedDet,tr,spinMatrix,det_submatrix_equiv_self]
    change Complex.exp 0 * (_ * _) = _
    rw [neg_zero,Complex.exp_zero,one_mul,mul_one]
    rfl
  simp_rw [←he,←eq]
  exact (((smooth_restored_weight hV).2.2 n).tendsto_at (Set.mem_univ 0)).comp spin_exhaust

variable {I : Type} [Fintype I] (u : I → UnitVector OSFourSpace)
  (p : I → NormalReciprocalLattice D.reciprocal) (a : I → ℂ) (h : PlaneField F u p a)

include ha hp hm h in
theorem response_limit :
    Tendsto (fun q => responseTrace D q u p a m σ) atTop
      (𝓝 (connected (fun t => (scalarDet D hs F m t : ℂ)))) := by
  have hz : (scalarDet D hs F m 0 : ℂ) ≠ 0 := by
    have hb : 1 ≤ scalarDet D hs F m 0 :=
      (UV.HeatLinkDeterminant.fixed_vacuum_bounds hs hm 0 F.ha hp (spinBasis D 2)).1
    exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hb).ne'
  have h₀ := derivative_limit D hs F hp ha m 0
  simp only [iteratedDeriv_zero] at h₀
  simp_rw [← finite_response D _ hs F hp hm u p a h]
  exact ((derivative_limit D hs F hp ha m 2).div h₀ hz).sub
    (((derivative_limit D hs F hp ha m 1).div h₀ hz).pow 2)

end UV.ThermalTrace