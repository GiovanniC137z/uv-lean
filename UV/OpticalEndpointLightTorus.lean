import UV.OpticalEndpointLightProbe
import UV.ContinueOrderedTorusShell

/-! Real transverse modes on a three-torus. The two signs enumerate sine and cosine and the second index enumerates the two polarizations. Any subfamily is allowed, in particular the complement of one selected real mode. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.RadialPhoton
variable {I:Type}

structure Torus (I:Type) where
  d:ℝ
  gap:0<d
  slot:I→OrderedHopWinding × Fin 2
  distinct:Function.Injective slot
  live:∀ i,(slot i).1≠0
  k:I→ℝ
  lower:∀ i,‖orderedTorusMomentum (fun _=>d) (slot i).1‖≤k i

namespace Torus
variable (L:Torus I)
def price (r:ℝ) (n:OrderedHopWinding):ℝ≥0∞:=
  if n=0 then 0 else
  ENNReal.ofReal (exp (-(2*(r/4)*‖orderedTorusMomentum (fun _=>L.d) n‖))/
    ‖orderedTorusMomentum (fun _=>L.d) n‖)
theorem positive (i:I):0<L.k i:=
  (L.gap.trans_le (ordered_torus_gap L.gap (fun _=>le_rfl) (L.live i))).trans_le (L.lower i)

theorem trace {r:ℝ} (h:0<r):
    let f:=fun n=>(L.price r n).toReal
    Summable f ∧ ∑' n,f n≤26/L.d*(exp (2*(r/4)*L.d)/(2*(r/4)*L.d)^2):=by
  intro f
  have a:=L.gap
  have t:= (ordered_torus_spatial_chord_budgets (δ:=fun _=>L.d)
    a (fun _=>le_rfl) (by positivity : 0<r/4)).1
  have m:=ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=26/L.d))
    (ENNReal.ofReal_ne_top (r:=exp (2*(r/4)*L.d)/(2*(r/4)*L.d)^2))
  have w:(∑' n,L.price r n)≠⊤:=ne_of_lt (t.trans_lt (lt_top_iff_ne_top.mpr m))
  refine ⟨ENNReal.summable_toReal w,?_⟩
  have k:=ENNReal.toReal_mono m t
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    ENNReal.tsum_toReal_eq (by intro n;split;exact ENNReal.zero_ne_top;exact ENNReal.ofReal_ne_top)] at k
  exact k

theorem doubled {r:ℝ} (h:0<r):
    let f:=fun i=>(L.price r (L.slot i).1).toReal
    Summable f ∧ ∑' i,f i≤26/L.d*(exp (2*(r/4)*L.d)/(2*(r/4)*L.d)^2)*2:=by
  intro f
  let a:=fun n=>(L.price r n).toReal
  let b:=fun _:Fin 2=>(1:ℝ)
  have k:Summable b:=(hasSum_fintype b).summable
  have s:=(L.trace h).1
  have u:Summable (fun j:OrderedHopWinding × Fin 2=>a j.1*b j.2):=
    s.mul_of_nonneg k (fun _=>ENNReal.toReal_nonneg) (fun _=>zero_le_one)
  have m:Summable f:=by simpa [f,a,b,Function.comp_def] using u.comp_injective L.distinct
  refine ⟨m,(m.tsum_le_tsum_of_inj L.slot L.distinct (fun i _=>by simp [a,b])
    (fun i=>by simp [a,b,f]) u).trans ?_⟩
  rw [←tsum_mul_tsum_of_summable_norm s.norm k.norm,show (∑' j,b j)=2 by simp [tsum_fintype,b]]
  exact mul_le_mul_of_nonneg_right (L.trace h).2 (by norm_num : (0:ℝ)≤2)
end Torus


end UV.RadialLight
