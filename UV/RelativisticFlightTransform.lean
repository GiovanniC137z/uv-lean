import UV.RelativisticFlightPropagation

/-! Discrete integration by parts in the actual carrier phase. The one-step proof telescopes for any deterministic partition. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}
variable {hm:0<m}

def diffSum (x:ℕ→ℝ) (a:ℕ→ℂ) (p:S) (j:ℕ) (w:Track):=
  ∑ i∈Finset.range j,a i*(Z p (x (i+1)) w-Z p (x i) w)
theorem diffSum_m (x:ℕ→ℝ) (a:ℕ→ℂ) (p:S) (j:ℕ):Measurable (diffSum x a p j):=
  Finset.measurable_sum _ fun _ _=>measurable_const.mul ((Z_m ..).sub (Z_m ..))
theorem diffSum_succ (x:ℕ→ℝ) (a:ℕ→ℂ) (p:S) (j:ℕ) (w:Track):
    (diffSum x a p (j+1) w).re=(diffSum x a p j w).re+kick p (a j) (x j) (x (j+1)) w:=by
  rw [diffSum,Finset.sum_range_succ,Complex.add_re];rfl

variable {x:ℕ→ℝ} {a:ℕ→ℂ} {p:S}
theorem diff_past (l:Monotone x) (j:ℕ):Scalar hm T (x j) (fun w=>(diffSum x a p j w).re):=by
  induction j with
  | zero=>simp only [diffSum,Finset.range_zero,Finset.sum_empty];exact Scalar.const _
  | succ j ih=>
    simp_rw [diffSum_succ]
    exact (ih.mono (l (Nat.le_succ j))).add (kick_past _ _ (l (Nat.le_succ j)))

theorem guard_price (hm:0<m) (l:Monotone x) (z:x 0=0)
    (b:∀ i,‖a i‖*(1+‖p‖)≤1) (j:ℕ) (e:x j≤T) {n:ℕ} (hn:0<n):
    (∫ w,guard n (diffSum x a p j w).re ∂law m T)≤exp (growth n*x j):=by
  induction j with
  | zero=>
    have r:2*n≠0:=by omega
    simp [guard,diffSum,r,z]
  | succ j ih=>
    have k:=l (Nat.le_succ j)
    have q:0≤x j:=z.symm.le.trans (l (Nat.zero_le _))
    simp_rw [diffSum_succ]
    refine (propagation (diff_past (hm:=hm) (a:=a) l j) (b j) q k e hn).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (k.trans e)) (exp_pos _).le).trans_eq ?_
    rw [←exp_add];congr 1;ring

theorem diff_real (hm:0<m) (l:Monotone x) (z:x 0=0)
    (b:∀ i,‖a i‖*(1+‖p‖)≤1) (j:ℕ) (e:x j≤T) {n:ℕ} (hn:0<n):
    (∫⁻ w,ENNReal.ofReal (|(diffSum x a p j w).re|^(2*n)) ∂law m T)≤
      ENNReal.ofReal (exp (growth n*x j)):=by
  have k:=((diff_past (a:=a) (p:=p) (hm:=hm) (T:=T) l j).guard_mom n).int
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (guard_price hm l z b j e hn))
  rw [ofReal_integral_eq_lintegral_ofReal k (.of_forall fun _=>guard_nn ..)]
  refine lintegral_mono fun w=>ENNReal.ofReal_le_ofReal ?_
  rw [pow_mul,sq_abs,←pow_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem diff_complex (hm:0<m) (l:Monotone x) (z:x 0=0)
    (b:∀ i,‖a i‖*(1+‖p‖)≤1) (j:ℕ) (e:x j=T) {n:ℕ} (hn:0<n):
    (∫⁻ w,ENNReal.ofReal (‖diffSum x a p j w‖^(2*n)) ∂law m T)≤
      ENNReal.ofReal (2^(2*n)*(exp (growth n*T)+exp (growth n*T))):=by
  let u:=fun i=> -Complex.I * a i
  have h:∀ i,‖u i‖*(1+‖p‖)≤1:=by simpa [u,norm_mul] using b
  have c (w:Track):(diffSum x a p j w).im=(diffSum x u p j w).re:=by
    have d:diffSum x u p j w= -Complex.I*diffSum x a p j w:=by
      simp only [diffSum,u,Finset.mul_sum,mul_assoc]
    rw [d];simp
  have t:=diff_real hm l z b j e.le hn
  have r:=diff_real hm l z h j e.le hn
  rw [e] at t r
  refine combine (diffSum_m ..) _ (exp_pos _).le t ?_
  simp_rw [c];exact r


end UV.Flight
