import UV.RigidSpatialCurrentEnergy
import UV.RigidFinishPolar

/-! Translation to the moving coordinates and identification of the
coupling of the transverse polar channels with the conserved current. -/
noncomputable section
namespace UV.RigidFinish
open UV.SectorPlane MeasureTheory Real
open scoped RealInnerProductSpace

theorem moving_source (a e:ℝ) (v:Spatial) (t:ℝ) (x:Spatial) :
    rigidSource a e v t (x+t • v) = rigidSource a e v 0 x := by
  simp [rigidSource]

theorem projected_forward {a:ℝ} (ha:0<a) (e:ℝ) (v:Spatial) (t:ℝ)
    (k:Spatial) (u:UnitVector Spatial) :
    (∫ x:Spatial, Complex.exp (-(⟪x,k⟫:ℂ)*Complex.I)*
        (⟪(rigidSource a e v t x).2,u.val⟫:ℂ)) =
      ((⟪v,u.val⟫*e:ℝ):ℂ)*Complex.exp (-((t*⟪v,k⟫:ℝ):ℂ)*Complex.I)*(exp (-a*‖k‖):ℂ) := by
  rw [←rigid_forward ha]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [rigidSource,Prod.smul_snd,real_inner_smul_left,Prod.smul_fst,smul_eq_mul,mul_one]
  rw [mul_comm _ ⟪v,u.val⟫]

/-- The polar Jacobian is included on the coupling side, so the vector
on the L²(dr dΩ) chart has a factor r in front of the field normalization. -/
theorem Polarization.current_vertex (P:Polarization) {a:ℝ} (ha:0<a) (e:ℝ) (v:Spatial)
    (t:ℝ) (q:Mode) (hr:0<q.2) :
    let k:=q.2 • q.1.1.val
    let u:=P.basis q.1.1 q.1.2.succ
    (P.coupling e a v q:ℂ) =
      -(q.2:ℂ)/(↑(√((2*π)^3) * √(2*q.2):ℝ):ℂ) *
      ∫ x:Spatial,Complex.exp (-(⟪x,k⟫:ℂ)*Complex.I)*
        (⟪(rigidSource a e v t (x+t • v)).2,u⟫:ℂ) := by
  intro k u
  let U:UnitVector Spatial := ⟨u,(P.basis q.1.1).orthonormal.1 _⟩
  have nk : ‖k‖=q.2 := by
    unfold k;rw [norm_smul,q.1.1.property,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  simp_rw [moving_source]
  have hh := projected_forward ha e v 0 k U
  change (∫ x:Spatial, Complex.exp (-(⟪x,k⟫:ℂ)*Complex.I)*
        (⟪(rigidSource a e v 0 x).2,u⟫:ℂ)) = _ at hh
  rw [hh,nk,P.coupling_eq e a v q hr]
  dsimp only [U,u]
  simp only [zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,mul_one]
  push_cast
  ring

end UV.RigidFinish
