import UV.ZeroKuboPointwise

/-! Three values describe the two opposite physical backgrounds and zero. The two first differences are controlled in squared norm and their sum in norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


abbrev Sign:=Option Bool
abbrev up:Sign:=some true
abbrev down:Sign:=some false
abbrev Radius:=Icc (0:ℝ) 1
abbrev Path (Ω:Type):=Ω→Radius→Sign→ℂ

structure Bound (p v:ℝ) (f:Sign→ℂ):Prop where
  size:∀ s,‖f s‖≤p
  step:∀ s,‖f s-f none‖^2≤p*v
  second:‖(f up-f none)+(f down-f none)‖≤v

theorem cross {a b u v:ℝ} (hp:0≤p) (hq:0≤q) (hu:0≤u) (hv:0≤v)
    (ha:a^2≤p*u) (hb:b^2≤q*v):2*a*b≤u*q+p*v:=by
  apply le_of_sq_le_sq _ (by positivity)
  have k:=mul_le_mul ha hb (sq_nonneg _) (mul_nonneg hp hu)
  nlinarith only [k,sq_nonneg (u*q-p*v)]

theorem triangle {a b u v:ℝ} (hp:0≤p) (hq:0≤q) (hu:0≤u) (hv:0≤v)
    (ha:a^2≤p*u) (hb:b^2≤q*v):(a+b)^2≤(p+q)*(u+v):=by
  linarith only [ha,hb,cross hp hq hu hv ha hb]

namespace Bound
variable {f g:Sign→ℂ} {u v:ℝ} (h:Bound p u f) (k:Bound q v g)
include h
theorem nn:0≤p:=(norm_nonneg _).trans (h.size none)
theorem price:0≤u:=(norm_nonneg _).trans h.second
theorem grow (e:p≤q) (l:u≤v):Bound q v f:=
  ⟨fun i=>(h.size i).trans e,fun i=>(h.step i).trans
    (mul_le_mul e l h.price (h.nn.trans e)),h.second.trans l⟩

include k in
theorem add:Bound (p+q) (u+v) (fun s=>f s+g s):=by
  have d (s:Sign):f s+g s-(f none+g none)=(f s-f none)+(g s-g none):=by abel
  refine ⟨fun s=>(norm_add_le ..).trans (add_le_add (h.size s) (k.size s)),fun s=>?_,?_⟩
  · rw [d]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
      (triangle h.nn k.nn h.price k.price (h.step _) (k.step _))
  rw [d,d,add_add_add_comm]
  exact (norm_add_le ..).trans (add_le_add h.second k.second)

theorem scale {r:ℂ} {a:ℝ} (hr:‖r‖≤a):
    Bound (a*p) (a*u) (fun s=>r*f s):=by
  have h₀:0≤a:=(norm_nonneg _).trans hr
  refine ⟨fun s=>?_,fun s=>?_,?_⟩
  · rw [norm_mul];exact mul_le_mul hr (h.size _) (norm_nonneg _) h₀
  · rw [←mul_sub,norm_mul,mul_pow,mul_mul_mul_comm a p a,←sq]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr 2) (h.step _) (sq_nonneg _) (sq_nonneg _)
  rw [←mul_sub,←mul_sub,←mul_add,norm_mul]
  exact mul_le_mul hr h.second (norm_nonneg _) h₀

end Bound

end Fluctuation
end UV.HeatBulk
