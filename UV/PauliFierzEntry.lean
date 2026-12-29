import UV.PauliFierzContinuity
import UV.PauliFierzCommute
import UV.PauliFierzMeasurable
import UV.PauliFierzFreeStrong
import UV.PauliFierzPolynomial

/-! Open amplitudes with a vacuum on the exact side. The complex heat column is preserved up to the final real matrix element. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open Spectral

def lift (f:Wave):Fock:=by
  classical
  exact if h:Test f then embed h.ket else 0

theorem Test.lift_eq {f:Wave} (h:Test f):lift f=embed h.ket:=by
  rw [lift,dif_pos h]

namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def colV (t:ℝ):=B.T x e t (embed v)
def entry (t:ℝ) (f:Wave):=⟪B.colV x e t,lift f⟫.re
def bare (t:ℝ) (f:Wave):=⟪embed v,lift (B.free t f)⟫.re

theorem colV_norm (t:ℝ):‖B.colV x e t‖≤1:=
  (heat_contract (embed v) (B.R_positive x e) t).trans_eq ((embed_norm _).trans v_norm)

theorem colV_cont : ContinuousOn (B.colV x e) (Ici 0):=
  heat_continuous (B.R_sa x e) (embed v) (B.R_positive x e) (B.R_dense x e)

theorem colV_zero : B.colV x e 0=embed v:=by
  rw [colV,T,heat_zero (B.R_sa x e)]
  rfl

theorem colV_der {t:ℝ} (b:0<t):
    HasDerivAt (B.colV x e) (-B.T x e t (B.vacuumImage x e)) t:=by
  have l:=heat_derivative (B.R_sa x e) (B.vacuumImage x e) (B.R_positive x e) (B.R_dense x e) b
  rw [B.on_image] at l
  exact l

theorem colV_swap (z:D) (t:ℝ):
    ⟪B.T x e t (B.vacuumImage x e),embed z⟫=⟪B.colV x e t,embed (B.H x e z)⟫:=by
  have b:=transfer_swap (B.R_sa x e) (B.vacuumImage x e) (embed (B.H x e z)) t
  rw [R_core,on_image] at b
  exact b

theorem entry_vac (t:ℝ) : B.entry x e t vac=B.transfer x e t:=by
  rw [entry,vacuum.lift_eq]
  exact congrArg Complex.re (swap (heat_sa (B.R x e) t) (embed v) (embed v))

theorem entry_le (t:ℝ) {f:Wave} (h:Test f) : |B.entry x e t f|≤‖h.ket‖:=by
  rw [entry,h.lift_eq]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (B.colV_norm x e t)).trans_eq (embed_norm _)))
end Charge

end UV.PauliFierz
