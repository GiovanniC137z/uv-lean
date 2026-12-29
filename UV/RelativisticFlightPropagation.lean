import UV.RelativisticFlightDrift

/-! A polynomial moment grows by at most the exponential of elapsed time. The bound is independent of the mesh, mass label and spatial momentum. -/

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

variable {p:S} {c:ℂ} {u:Track→ℝ}
theorem second_cost (a:Scalar hm T s u) (b:‖c‖*(1+‖p‖)≤1) (hs:0≤s) (l:s≤t) (ht:t≤T) (n:ℕ):
    (∫ w,guard n (u w)*(kick p c s t w)^2 ∂law m T)≤
    (2*(t-s))*(∫ w,guard n (u w) ∂law m T):=by
  have g:=a.guard_mom n
  have j:0≤(∫ w,guard n (u w) ∂law m T):=integral_nonneg fun _=>guard_nn ..
  have d:=decay_cost hm p l
  have k:=kick_scale b
  calc
    _ ≤ ∫ w,‖c‖^2*(guard n (u w)*‖Z p t w-Z p s w‖^2) ∂law m T:=by
      refine integral_mono (((g.mono l).mul ((kick_past p c l).pow 2)).int)
        (((g.mono l).mul (Past.square p l)).int.const_mul _) fun w=>?_
      rw [mul_left_comm,←mul_pow,←sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (kick_norm ..) 2) (guard_nn ..)
    _ = ‖c‖^2*(2*(1-decay m p s t))*(∫ w,guard n (u w) ∂law m T):=by
      rw [integral_const_mul,g.second p hs l ht];ring
    _ ≤ _ :=by
      apply mul_le_mul_of_nonneg_right _ j
      have e:‖p‖*‖c‖^2≤1:=by
        rw [sq,←mul_assoc]
        exact (mul_le_of_le_one_right (by positivity) k.1).trans k.2
      calc
        _ ≤ ‖c‖^2*(2*((t-s)*‖p‖)):=by gcongr;exact d.2
        _ = 2*(t-s)*(‖p‖*‖c‖^2):=by ring
        _ ≤ _ :=mul_le_of_le_one_right (by linarith) e

def growth (n:ℕ):ℝ:=(2*n:ℕ)+remain (2*n)*2
theorem growth_nn (n:ℕ):0≤growth n:=by have a:=remain_nn (2*n);unfold growth;positivity

theorem propagation (a:Scalar hm T s u) (b:‖c‖*(1+‖p‖)≤1) (hs:0≤s) (l:s≤t) (ht:t≤T)
    {n:ℕ} (hn:0<n):
    (∫ w,guard n (u w+kick p c s t w) ∂law m T)≤
    exp (growth n*(t-s))*(∫ w,guard n (u w) ∂law m T):=by
  have g:=a.guard_mom n
  have k:=kick_past (hm:=hm) (T:=T) p c l
  have i:=((a.pow (2*n-1)).mono l).mul k
  have j:=(g.mono l).mul (k.pow 2)
  have z:0≤(∫ w,guard n (u w) ∂law m T):=integral_nonneg fun _=>guard_nn ..
  let N:ℝ:=(2*n:ℕ)
  calc
    _ ≤ ∫ w,guard n (u w)+N*(u w^(2*n-1)*kick p c s t w)+
        remain (2*n)*(guard n (u w)*kick p c s t w^2) ∂law m T:=by
      refine integral_mono (((a.mono l).add k).guard_mom n).int
        ((g.int.add (i.int.const_mul _)).add (j.int.const_mul _)) fun w=>?_
      have e:=expansion_bound (u w) (kick_small b s t w) hn
      unfold guard N;linarith
    _ ≤ (1+growth n*(t-s))*(∫ w,guard n (u w) ∂law m T):=by
      have e:Integrable (fun w=>guard n (u w)+N*(u w^(2*n-1)*kick p c s t w)) (law m T):=
        g.int.add (i.int.const_mul _)
      rw [integral_add e (j.int.const_mul (remain (2*n))),
        integral_add g.int (i.int.const_mul N),integral_const_mul,integral_const_mul]
      refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (first_cost a b hs l ht n) (by unfold N;positivity : 0≤N)))
        (mul_le_mul_of_nonneg_left (second_cost a b hs l ht n) (remain_nn _))).trans_eq ?_
      unfold growth N;ring
    _ ≤ _ :=mul_le_mul_of_nonneg_right ((add_comm ..).le.trans (add_one_le_exp _)) z


end UV.Flight
