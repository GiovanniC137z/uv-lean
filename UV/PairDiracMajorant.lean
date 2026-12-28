import UV.PairDiracWords
import UV.ContinueNormalPhotonEnvelope

/-! Each word is bounded by one of finitely many translates. The
choice of center can depend on all momenta. In particular it is
unnecessary to assume bounded internal photon transfers. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
open ContinuousMap
variable {X : Type} [TopologicalSpace X] {n m : ℕ} {F G : Symbol X}

def BoundedWord (n : ℕ) (F : Symbol X) : Prop :=
  ∃ B : ℝ, 0≤B ∧ ∃ S : Finset C(X,Momentum), ∀ x k, ∃ p∈S,
    ‖F x k‖≤ B*normalPhotonWeight n (k+p x)

theorem weight_mono {u v : Momentum} (h : ‖u‖ ≤ ‖v‖) (n : ℕ) :
    normalPhotonWeight n v ≤ normalPhotonWeight n u := by
  unfold normalPhotonWeight
  gcongr

theorem bound_one {B : ℝ} (hb : 0 ≤ B) (p : C(X,Momentum))
    (hf : ∀ x k,‖F x k‖≤B*normalPhotonWeight n (k+p x)) : BoundedWord n F :=
  ⟨B,hb,{p},fun x k => ⟨p,Finset.mem_singleton_self _,hf x k⟩⟩

theorem fixed_decay (k : Momentum) :
    ‖kernel fixed k‖≤4*normalPhotonWeight 1 k := by
  apply (fixed_bound k).trans
  unfold ray normalPhotonWeight
  rw [pow_one,← div_eq_mul_inv,← div_eq_mul_inv]
  have h : 1+‖k‖≤2*Real.sqrt (1+‖k‖^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (1-‖k‖)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem bound_add (hf : BoundedWord n F) (hg : BoundedWord n G) :
    BoundedWord n (fun x k => F x k+G x k) := by
  classical
  obtain ⟨A,ha,S,hs⟩ := hf
  obtain ⟨B,hb,T,ht⟩ := hg
  refine ⟨A+B,add_nonneg ha hb,S∪T,fun x k => ?_⟩
  obtain ⟨p,hp,h⟩ := hs x k
  obtain ⟨q,hq,g⟩ := ht x k
  rcases le_total ‖k+p x‖ ‖k+q x‖ with d|d
  · refine ⟨p,Finset.mem_union_left _ hp,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h (g.trans
      (mul_le_mul_of_nonneg_left (weight_mono d n) hb)))
  · refine ⟨q,Finset.mem_union_right _ hq,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.trans
      (mul_le_mul_of_nonneg_left (weight_mono d n) ha)) g)

theorem weight_mul (u : Momentum) (a b : ℕ) :
    normalPhotonWeight (a+b) u=normalPhotonWeight a u*normalPhotonWeight b u := by
  simp only [normalPhotonWeight,pow_add,mul_inv]

theorem bound_mul (hf : BoundedWord n F) (hg : BoundedWord m G) :
    BoundedWord (n+m) (fun x k => F x k*G x k) := by
  classical
  obtain ⟨A,ha,S,hs⟩ := hf
  obtain ⟨B,hb,T,ht⟩ := hg
  refine ⟨A*B,mul_nonneg ha hb,S∪T,fun x k => ?_⟩
  obtain ⟨p,hp,h⟩ := hs x k
  obtain ⟨q,hq,g⟩ := ht x k
  rcases le_total ‖k+p x‖ ‖k+q x‖ with d|d
  · refine ⟨p,Finset.mem_union_left _ hp,?_⟩
    rw [weight_mul,mul_mul_mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul h
      (g.trans (mul_le_mul_of_nonneg_left (weight_mono d m) hb))
      (norm_nonneg _) ((norm_nonneg _).trans h))
  · refine ⟨q,Finset.mem_union_right _ hq,?_⟩
    rw [weight_mul,mul_mul_mul_comm]
    have h' := h.trans (mul_le_mul_of_nonneg_left (weight_mono d n) ha)
    exact (norm_mul_le _ _).trans (mul_le_mul h' g (norm_nonneg _) ((norm_nonneg _).trans h'))

theorem word_bound (h : Word X n F) : BoundedWord n F := by
  induction h with
  | vanish => exact bound_one (B:=0) le_rfl 0 (by simp)
  | id => exact bound_one (B:=1) zero_le_one 0 (by simp [normalPhotonWeight])
  | spin _ hu =>
    exact bound_one (B:=1) zero_le_one 0 (by
      intro x k
      simpa [normalPhotonWeight,slash_norm] using hu x)
  | @pole z s hz p hp =>
    exact bound_one (B:=2) (by norm_num) ⟨_,hp⟩ (by
      intro x k
      simpa [normalPhotonWeight] using kernel_two (z x,s) (k+p x)
      )
  | anchor hp => exact bound_one (B:=4) (by norm_num) ⟨_,hp⟩ fun _ _ => fixed_decay _
  | neg _ i =>
    obtain ⟨A,ha,S,hs⟩ := i
    exact ⟨A,ha,S,by simpa only [norm_neg] using hs⟩
  | add _ _ i j => exact bound_add i j
  | mul _ _ i j => exact bound_mul i j

end UV.PairPlane.Diagonal
