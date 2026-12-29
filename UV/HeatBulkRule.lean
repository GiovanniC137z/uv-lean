import UV.HeatBulkIncrement

/-! A product rule for the two backgrounds. There is no independence assumption for the two factors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


namespace Bound
variable {f g:Sign→ℂ} {u v:ℝ} (h:Bound p u f) (k:Bound q v g)
include h k

theorem mul:Bound (4*(p*q)) (2*(u*q+p*v)) (fun s=>f s*g s):=by
  have hp:=h.nn
  have hq:=k.nn
  have hu:=h.price
  have hv:=k.price
  have r (s:Sign):f s*g s-f none*g none=
      (f s-f none)*g s+f none*(g s-g none):=by ring
  refine ⟨fun s=>?_,fun s=>?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (h.size s) (k.size s) (norm_nonneg _) hp).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [r]
    have a:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((f s-f none)*g s)
      (f none*(g s-g none))) 2
    apply a.trans
    have g₁:‖(f s-f none)*g s‖^2≤p*u*q^2:=by
      rw [norm_mul,mul_pow]
      exact mul_le_mul (h.step s) (pow_le_pow_left₀ (norm_nonneg _) (k.size s) 2)
        (sq_nonneg _) (by positivity)
    have g₂:‖f none*(g s-g none)‖^2≤p^2*(q*v):=by
      rw [norm_mul,mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.size none) 2)
        (k.step s) (sq_nonneg _) (by positivity)
    linarith only [g₁,g₂,sq_nonneg (‖(f s-f none)*g s‖-‖f none*(g s-g none)‖),
      mul_nonneg (mul_nonneg hp hu) (sq_nonneg q),mul_nonneg (sq_nonneg p) (mul_nonneg hq hv)]
  let a:=(f up-f none)+(f down-f none)
  let b:=(g up-g none)+(g down-g none)
  let m:=fun s=>(f s-f none)*(g s-g none)
  have h₁:‖a*g none‖≤u*q:=by rw [norm_mul];exact mul_le_mul h.second (k.size _) (norm_nonneg _) hu
  have h₂:‖f none*b‖≤p*v:=by rw [norm_mul];exact mul_le_mul (h.size _) k.second (norm_nonneg _) hp
  have h₃ (s:Sign):‖m s‖≤(u*q+p*v)/2:=by
    unfold m;rw [norm_mul];linarith only [cross hp hq hu hv (h.step s) (k.step s)]
  rw [show f up*g up-f none*g none+(f down*g down-f none*g none)=
    a*g none+f none*b+(m up+m down) by unfold a b m;ring]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂))
    ((norm_add_le ..).trans (add_le_add (h₃ _) (h₃ _)))).trans_eq (by ring))

end Bound

end Fluctuation
end UV.HeatBulk
