import UV.RelativisticFlightPast

/-! The conditional expectation identity is derived on the past algebra from the characteristic functional. No independent-increment axiom is added. -/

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

def decay (m:ℝ) (p:S) (s t:ℝ):=exp (-(t-s)*psi m ‖p‖)

theorem decay_cost (hm:0<m) (p:S) (h:s≤t):
    0≤1-decay m p s t ∧ 1-decay m p s t≤(t-s)*‖p‖:=by
  have a:=psi_pos m ‖p‖
  have b:=sub_nonneg.mpr h
  unfold decay
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by rw [neg_mul];exact neg_nonpos.mpr (mul_nonneg b a))),
    le_trans (by linarith [Real.add_one_le_exp (-(t-s)*psi m ‖p‖)] :
      1-exp (-(t-s)*psi m ‖p‖)≤(t-s)*psi m ‖p‖)
      (mul_le_mul_of_nonneg_left (psi_bound hm (norm_nonneg p)) b)⟩

namespace Past

theorem indep (a:Past hm T s x) {Q:ℝ→S} (q:Test Q) (r:∀ u,u≤s→Q u=0) (v:Past hm T t (echo Q)) (l:s≤t):
    (∫ w,x w*echo Q w ∂law m T)=(∫ w,x w ∂law m T)*(∫ w,echo Q w ∂law m T):=by
  induction a with
  | basic c H b p=>
    simp_rw [mul_assoc,integral_const_mul]
    rw [split_characteristic hm T b q (fun u=>by
      rcases lt_or_ge s u with f|f
      · exact Or.inl (p u f)
      exact Or.inr (r u f)),mul_assoc]
  | add u k a b=>
    simp_rw [add_mul]
    rw [integral_add (((u.mono l).mul v).int) (((k.mono l).mul v).int),integral_add u.int k.int,
      a,b,add_mul]
  | congr u e a=>
    rw [←integral_congr_ae e,←a]
    apply integral_congr_ae
    filter_upwards [e] with w h
    rw [h]

theorem expected (a:Past hm T s x) (p:S) (hs:0≤s) (l:s≤t) (ht:t≤T):
    (∫ w,x w*Z p t w ∂law m T)=(decay m p s t:ℂ)*(∫ w,x w*Z p s w ∂law m T):=by
  have q:=step_test (D:=Ioc s t) measurableSet_Ioc p
  have u:Past hm T t (echo (step (Ioc s t) p)):=
    atom q fun v h=>by simp [step,not_le.mpr h]
  have e: (fun w=>x w*Z p t w)=ᵐ[law m T] (fun w=>x w*Z p s w*echo (step (Ioc s t) p) w):=by
    filter_upwards [advance hm T p l] with w h
    rw [mul_assoc,h]
  rw [integral_congr_ae e,(a.mul (phase p le_rfl)).indep q
    (fun v h=>by simp [step,not_lt.mpr h]) u l,symbol_step hm T measurableSet_Ioc p,
    clock hs l ht,mul_comm]
  rfl

end Past


end UV.Flight
