import UV.OpticalEndpointLightAlgebra
import UV.OpticalEndpointLightTests

/-! The two ladder operations commute with the rest Hamiltonian and have explicit commutators with the kinetic and magnetic squares. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

variable {x y:M.D}
theorem creator (x y:M.D):⟪M.raise x,M.base y⟫=⟪M.base x,M.lower y⟫:=
  adjoint_shift (fun _=>rfl) (fun _=>rfl)
theorem annihilator (x y:M.D):⟪M.lower x,M.base y⟫=⟪M.base x,M.raise y⟫:=by
  rw [←inner_conj_symm,←creator,inner_conj_symm]

abbrev read (x:M.D):=liftOp M.field (M.base x)
theorem magnetic_skew (x y:M.D):⟪M.mark x,M.read y⟫= -⟪M.read x,M.mark y⟫:=by
  have z (u v:M.D):⟪M.up u,M.read v⟫=⟪M.read u,M.dn v⟫:=
    adjoint_shift (M.up_at u) (M.dn_at v)
  have j:⟪M.dn x,M.read y⟫=⟪M.read x,M.up y⟫:=by
    rw [←inner_conj_symm,←z,inner_conj_symm]
  rw [diff,diff,inner_sub_left,inner_sub_right,z,j,neg_sub]

variable (a:M.Regular x) (b:M.Regular y)
theorem occupation_rise:⟪M.lower (M.rise a),M.lower y⟫=
    ⟪M.lower x,M.lower (M.fall b)⟫+⟪M.raise x,M.base y⟫:=by
  have h:∀ i,(M.lower (M.rise a)-M.base x) i=inc (M.lower x) i:=by
    intro i
    change dec (M.base (M.rise a)) i-M.base x i=_
    rw [M.rise_base]
    exact sub_eq_of_eq_add (dec_inc (M.base x) i)
  have g:∀ i,M.lower (M.fall b) i=dec (M.lower y) i:=by
    intro i
    change dec (M.base (M.fall b)) i=_
    rw [M.fall_base]
  have k:=adjoint_shift h g
  rw [inner_sub_left] at k
  rw [creator]
  exact sub_eq_iff_eq_add.mp k

theorem raise_mark (i:ℕ):(M.mark (M.rise a)+M.read x) i=inc (M.mark x) i:=by
  change M.field (inc (M.base (M.rise a)) i-dec (M.base (M.rise a)) i)+M.field (M.base x i)=_
  rw [M.rise_base]
  change M.field (inc (inc (M.base x)) i-dec (inc (M.base x)) i)+M.field (M.base x i)=
    inc (fun n=>M.field (inc (M.base x) n-dec (M.base x) n)) i
  rw [inc_map,dec_inc,←map_add]
  congr 1
  simp only [inc,smul_sub]
  abel

theorem lower_mark (i:ℕ):(M.mark (M.fall b)+M.read y) i=dec (M.mark y) i:=by
  change M.field (inc (M.base (M.fall b)) i-dec (M.base (M.fall b)) i)+M.field (M.base y i)=_
  rw [M.fall_base]
  change M.field (inc (dec (M.base y)) i-dec (dec (M.base y)) i)+M.field (M.base y i)=
    dec (fun n=>M.field (inc (M.base y) n-dec (M.base y) n)) i
  rw [dec_map,←map_add]
  congr 1
  have t:dec (fun n=>inc (M.base y) n-dec (M.base y) n) i=
      dec (inc (M.base y)) i-dec (dec (M.base y)) i:=smul_sub ..
  rw [t,dec_inc]
  abel

end Mode

end UV.RadialLight
