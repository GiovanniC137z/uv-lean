import UV.PairDiracMajorant

/-! The charged loop integral is absolutely convergent with a uniform
bound on its full norm integral. A local envelope gives actual
continuity through exceptional momenta, with directions retained. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X : Type} [TopologicalSpace X] {F : Symbol X}

def tail (k : Momentum) := normalPhotonWeight 5 k

theorem tail_int : Integrable tail :=
  normal_photon_weight_integrable volume (by rw [finrank_euclideanSpace_fin];decide)
theorem tail_pos (k : Momentum) : 0≤tail k := by
  unfold tail normalPhotonWeight
  positivity

theorem joint_cont (h : Word X 5 F) (x : X) : Continuous (F x) :=
  (smooth h).comp (show Continuous (fun k : Momentum => (x,k)) by fun_prop)

theorem uniform_word (h : Word X 5 F) :
    ∃ B : ℝ,0≤B ∧ ∀ x,Integrable (F x) ∧ (∫ k,‖F x k‖) ≤ B := by
  obtain ⟨A,ha,S,hs⟩ := word_bound h
  refine ⟨∑ _p∈S,A*(∫ k,tail k), Finset.sum_nonneg (fun _ _ =>
    mul_nonneg ha (integral_nonneg tail_pos)),fun x => ?_⟩
  let f := fun (p : C(X,Momentum)) (k : Momentum) => A*tail (k+p x)
  have hi (p) : Integrable (f p) := (tail_int.comp_add_right (p x)).const_mul _
  have hm (k) : ‖F x k‖ ≤ ∑ p∈S,f p k := by
    obtain ⟨p,hp,g⟩ := hs x k
    exact g.trans (Finset.single_le_sum (f:=fun p => f p k)
      (fun i _ => mul_nonneg ha (tail_pos _)) hp)
  have hsum := integrable_finset_sum S fun p _ => hi p
  have hint := hsum.mono' (joint_cont h x).aestronglyMeasurable (ae_of_all _ hm)
  refine ⟨hint,(integral_mono hint.norm hsum hm).trans_eq ?_⟩
  rw [integral_finset_sum S (fun p _ => hi p)]
  exact Finset.sum_congr rfl fun p _ => by
    rw [show f p=fun k => A*tail (k+p x) by rfl,integral_const_mul,integral_add_right_eq_self]

theorem word_int (h : Word X 5 F) (x : X) : Integrable (F x) := by
  obtain ⟨_,_,u⟩ := uniform_word h
  exact (u x).1

theorem local_word (h : Word X 5 F) (y : X) :
    ∃ M : ℝ,∀ᶠ x in 𝓝 y,∀ k,‖F x k‖≤M*tail k := by
  obtain ⟨A,ha,S,hs⟩ := word_bound h
  let f := fun x => ∑ p∈S,A*(1+‖p x‖)^5
  have hc : Continuous f := by
    unfold f
    exact continuous_finset_sum _ fun p _ => by fun_prop
  refine ⟨f y+1,?_⟩
  filter_upwards [hc.continuousAt.eventually (ge_mem_nhds
    (show f y<f y+1 by linarith))] with x hx k
  obtain ⟨p,hp,g⟩ := hs x k
  have hh := normal_photon_weight_cell (norm_nonneg (p x)) (k+p x) (-p x) (le_of_eq (norm_neg _)) 5
  rw [add_neg_cancel_right] at hh
  apply (g.trans (mul_le_mul_of_nonneg_left hh ha)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (tail_pos k)
  exact (Finset.single_le_sum (f:=fun p : C(X,Momentum) => A*(1+‖p x‖)^5)
    (fun _ _ => by positivity) hp).trans hx

theorem word_cont [FirstCountableTopology X] (h : Word X 5 F) :
    Continuous (fun x => ∫ k,F x k) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M,hm⟩ := local_word h x
  refine continuousAt_of_dominated (Eventually.of_forall fun y =>
    (word_int h y).aestronglyMeasurable) (hm.mono fun y h' => ae_of_all _ h')
    (tail_int.const_mul M) (ae_of_all _ fun k => ?_)
  exact ((smooth h).comp (show Continuous (fun y : X => (y,k)) by fun_prop)).continuousAt

end UV.PairPlane.Diagonal
