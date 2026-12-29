import UV.PauliFierzIteration
import UV.PauliFierzTangent

/-! An exact Duhamel identity at arbitrary real charge, before truncation. Both insertions are absolutely integrable on the normalized interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable {f:Wave}
theorem duhamel (h:Test f) {t:ℝ} (k:0≤t) :
    B.entry x e t f = B.bare t f+
      (e * B.insert x true (B.entry x e) t f + e^2 * B.insert x false (B.entry x e) t f):=by
  rcases k.eq_or_lt with rfl|ht
  · simp only [entry,bare,colV_zero,free_zero,insert,zero_mul,mul_zero,add_zero]
  let a:=B.part x true (B.entry x e) t f
  let b:=B.part x false (B.entry x e) t f
  let g:=fun s=> -(t*(e*a s+e^2*b s))
  have hp:Integrable a unit:=B.exact_int x e true t h
  have hq:Integrable b unit:=B.exact_int x e false t h
  have hd (s) (p:s∈Ioo (0:ℝ) 1):HasDerivAt (B.bridge x e t f) (g s) s:=by
    have m:=Ioo_subset_Icc_self p
    simp only [g,a,b,part,step,left_of m,elapsed_of m,if_true,Bool.false_eq_true,if_false]
    exact B.bridge_derivative x e h ht p
  have hi:IntervalIntegrable g volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((hp.const_mul e).add (hq.const_mul (e^2))).const_mul t).neg
  have w:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (B.bridge_cont x e h ht.le) hd hi
  have l:B.bridge x e t f 0=B.entry x e t f:=by simp [bridge,entry,free_zero]
  have r:B.bridge x e t f 1=B.bare t f:=by simp [bridge,bare,colV_zero]
  unfold g at w
  rw [intervalIntegral.integral_of_le zero_le_one,l,r,integral_neg,integral_const_mul,
    integral_add (hp.const_mul _) (hq.const_mul _),integral_const_mul,integral_const_mul] at w
  change -(t*(e*(∫ s,a s ∂unit)+e^2*(∫ s,b s ∂unit)))=_ at w
  unfold insert
  change B.entry x e t f = B.bare t f+(e*(t*∫ s,a s ∂unit)+e^2*(t*∫ s,b s ∂unit))
  linarith

end Charge

end UV.PauliFierz
