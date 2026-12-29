import UV.RelativisticFlightConditional

/-! Real components of a finite trigonometric polynomial and its first two tested increment identities. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}
variable {s t:ℝ} {hm:0<m} {x y:Track→ℂ}

def Scalar {m:ℝ} (hm:0<m) (T s:ℝ) (x:Track→ℝ):Prop:=Past hm T s (fun w=>(x w:ℂ))
theorem Past.real (h:Past hm T s x):Scalar hm T s (fun w=>(x w).re):=by
  unfold Scalar
  simp_rw [Complex.re_eq_add_conj,div_eq_mul_inv]
  exact (h.add h.star).mul (Past.const _)

theorem re_int {W:Type} [MeasurableSpace W] {P:Measure W} {g:W→ℂ} (a:Integrable g P):
    (∫ w,(g w).re ∂P)=(∫ w,g w ∂P).re:=integral_re a

namespace Scalar
variable {u v:Track→ℝ}
theorem past (h:Scalar hm T s u):Past hm T s (fun w=>(u w:ℂ)):=h
theorem const (x:ℝ):Scalar hm T s (fun _=>x):=Past.const _
theorem int (h:Scalar hm T s u):Integrable u (law m T):=by
  have a:=h.past.int
  have b:Integrable (fun w=>(u w:ℂ).re) (law m T):=a.re
  simpa using b
theorem mono (h:Scalar hm T s u) (l:s≤t):Scalar hm T t u:=h.past.mono l
theorem add (h:Scalar hm T s u) (k:Scalar hm T s v):Scalar hm T s (fun w=>u w+v w):=by
  unfold Scalar;simp only [Complex.ofReal_add];exact h.past.add k.past
theorem mul (h:Scalar hm T s u) (k:Scalar hm T s v):Scalar hm T s (fun w=>u w*v w):=by
  unfold Scalar;simp only [Complex.ofReal_mul];exact h.past.mul k.past
theorem sub (h:Scalar hm T s u) (k:Scalar hm T s v):Scalar hm T s (fun w=>u w-v w):=by
  unfold Scalar;simp only [Complex.ofReal_sub];exact h.past.sub k.past
theorem pow (h:Scalar hm T s u) (n:ℕ):Scalar hm T s (fun w=>u w^n):=by
  unfold Scalar;simp only [Complex.ofReal_pow];exact h.past.pow n

theorem first (h:Scalar hm T s u) (p:S) (c:ℂ) (hs:0≤s) (l:s≤t) (ht:t≤T):
    (∫ w,u w*(c*(Z p t w-Z p s w)).re ∂law m T)=
    (decay m p s t-1)*(∫ w,u w*(c*Z p s w).re ∂law m T):=by
  have a:=h.past.mul (Past.const c)
  have b:=(a.mono l).mul (Past.phase (hm:=hm) (T:=T) p le_rfl)
  have d:=a.mul (Past.phase p le_rfl)
  have e (w):u w*(c*(Z p t w-Z p s w)).re=
      ((u w:ℂ)*c*Z p t w).re-((u w:ℂ)*c*Z p s w).re:=by
    rw [mul_assoc,mul_assoc,Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_sub,Complex.sub_re,mul_sub]
  have f (w):u w*(c*Z p s w).re=((u w:ℂ)*c*Z p s w).re:=by
    rw [mul_assoc,Complex.re_ofReal_mul]
  simp_rw [e,f]
  rw [integral_sub b.real.int d.real.int,re_int b.int,re_int d.int,a.expected p hs l ht,Complex.re_ofReal_mul,
    sub_mul,one_mul]

end Scalar


end UV.Flight
