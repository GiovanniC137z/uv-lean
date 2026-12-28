import UV.ZeroQuadraticJacobi
import UV.ZeroSpinContacts

/-! Finite trace formula for the real determinant on all four spin rows. -/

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

def spinJet (m : ℝ) (l : ℕ) (t : ℝ) : Matrix (Carrier q) (Carrier q) ℂ :=
  fun i j => iteratedDeriv l (fun r => spinMatrix D q hs F m r i j) t

theorem spin_path (m : ℝ) (l : ℕ) (t : ℝ) :
    HasDerivAt (spinJet D q hs F m l) (spinJet D q hs F m (l+1) t) t := by
  apply matrix_path
  intro i j
  have hd : ContDiff ℝ ∞ (fun r => spinMatrix D q hs F m r i j) :=
    section_entry_smooth D hs F (spinBox q) m (spinBoxEquiv q i) (spinBoxEquiv q j)
  unfold spinJet
  rw [iteratedDeriv_succ]
  exact (diff_at_order hd l t).hasDerivAt

include hp in
theorem spin_unit (m t : ℝ) : IsUnit (spinMatrix D q hs F m t) := by
  rw [Matrix.isUnit_iff_isUnit_det,spinMatrix,det_submatrix_equiv_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (section_unit D hs F hp _ m t)

include hp in
theorem spin_hessian (m : ℝ) :
    connected (fun s => (spinMatrix D q hs F m s).det) =
      sewn (spinMatrix D q hs F m 0)⁻¹ (spinJet D q hs F m 1 0)
        (spinJet D q hs F m 2 0) := by
  have hd (s) : HasDerivAt (spinMatrix D q hs F m) (spinJet D q hs F m 1 s) s := by
    have he : spinJet D q hs F m 0 = spinMatrix D q hs F m := by
      ext t i j : 3
      exact congrFun (iteratedDeriv_zero (fun r => spinMatrix D q hs F m r i j)) t
    exact he ▸ spin_path D q hs F m 0 s
  exact hessian hd (spin_path D q hs F m 1 0) (spin_unit D q hs F hp m)

variable {I : Type} [Fintype I] (u : I → UnitVector OSFourSpace)
  (p : I → NormalReciprocalLattice D.reciprocal) (a : I → ℂ) (h : PlaneField F u p a)

def contact (σ : ℝ) (l : ℕ) : Matrix (Carrier q) (Carrier q) ℂ :=
  fun i j => hop σ u p a l (carriers D q i.2) (carriers D q j.2) i.1 j.1

def responseTrace (m σ : ℝ) :=
  sewn (inverseBlock m σ (carriers D q)) (contact D q u p a σ 1) (contact D q u p a σ 2)

include h hm hp in
theorem finite_response :
    connected (fun s => (spinMatrix D q hs F m s).det) = responseTrace D q u p a m σ := by
  have hinv : (spinMatrix D q hs F m 0)⁻¹ = (m:ℂ) • inverseBlock m σ (carriers D q) := by
    apply Matrix.inv_eq_right_inv
    have he : spinMatrix D q hs F m 0 = (m:ℂ)⁻¹ • freeBlock m σ (carriers D q) :=
      Matrix.ext (spin_initial D q hs F u p a h hm)
    rw [he,smul_mul_assoc,mul_smul_comm,free_product hm,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hm.ne')]
  have hs' (l : ℕ) (hl : l ≠ 0) :
      (spinMatrix D q hs F m 0)⁻¹ * spinJet D q hs F m l 0 =
        inverseBlock m σ (carriers D q) * contact D q u p a σ l := by
    have he : spinJet D q hs F m l 0 = (m:ℂ)⁻¹ • contact D q u p a σ l := by
      ext i j : 1
      rw [spinJet,spin_derivative D q hs F u p a h,if_neg hl,zero_add]
      rfl
    rw [hinv,he,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hm.ne')]
  rw [spin_hessian D q hs F hp,responseTrace,sewn,sewn,hs' 1 (by decide),hs' 2 (by decide)]

end UV.ThermalTrace