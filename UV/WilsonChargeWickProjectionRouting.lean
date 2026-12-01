import UV.WilsonChargeWickProjection

/-! Elimination of the charged transfer delta functions on chains and
cycles. The free label is a genuine torus circulation, with explicit
prefix-sum offsets; a closed component requires zero total transfer. -/
noncomputable section
namespace UV.WilsonCharge
open Classical Finset UV.FurtherCurvatureShell
open scoped ENNReal

def routedChain {n : ℕ} (δ : Fin n→TorusMode) (base : TorusMode) (i : Fin (n+1)) :=
  base-Fin.partialSum δ i

def chainTransfers {n : ℕ} (δ : Fin n→TorusMode) (k : Fin (n+1)→TorusMode) : Prop :=
  ∀ i,k i.castSucc-k i.succ=δ i

private theorem chain_read {n : ℕ} (δ : Fin n→TorusMode) (base : TorusMode) :
    chainTransfers δ (routedChain δ base) := by
  intro i
  simp only [routedChain,Fin.partialSum_succ]
  abel

private theorem chain_unique {n : ℕ} {δ : Fin n→TorusMode} {k : Fin (n+1)→TorusMode}
    (h : chainTransfers δ k) : k=routedChain δ (k 0) := by
  funext i
  induction i using Fin.induction with
  | zero => simp [routedChain]
  | succ i ih =>
    have z := h i
    change k i.castSucc=k 0-Fin.partialSum δ i.castSucc at ih
    change k i.succ=k 0-Fin.partialSum δ i.succ
    rw [Fin.partialSum_succ,←z,ih]; abel

private theorem prefix_last {n : ℕ} (δ : Fin n→TorusMode) : Fin.partialSum δ (Fin.last n)=∑ i,δ i := by
  simp [Fin.partialSum,List.take_of_length_le,List.sum_ofFn]

def chainRoutingEquiv {n : ℕ} (δ : Fin n→TorusMode) :
    TorusMode ≃ {k : Fin (n+1)→TorusMode // chainTransfers δ k} where
  toFun base := ⟨routedChain δ base,chain_read δ base⟩
  invFun k := k.val 0
  left_inv _ := by simp [routedChain]
  right_inv k := Subtype.ext (chain_unique k.2).symm

def cycleTransfers {n : ℕ} (δ : Fin (n+1)→TorusMode) (k : Fin (n+1)→TorusMode) : Prop :=
  ∀ i,k i-k (i+1)=δ i

theorem cycle_transfer_iff {n : ℕ} (δ : Fin (n+1)→TorusMode) (k : Fin (n+1)→TorusMode) :
    cycleTransfers δ k ↔ (∑ i,δ i)=0 ∧ k=routedChain (Fin.init δ) (k 0) := by
  have init (h : cycleTransfers δ k) : chainTransfers (Fin.init δ) k := by
    intro i
    simpa only [Fin.coeSucc_eq_succ,Fin.init] using h i.castSucc
  constructor
  · intro h
    have eq := chain_unique (init h)
    refine ⟨?_,eq⟩
    have last := h (Fin.last n)
    rw [Fin.last_add_one,congrFun eq (Fin.last n)] at last
    simp only [routedChain,prefix_last] at last
    rw [Fin.sum_univ_castSucc,←last]
    change (∑ i,Fin.init δ i)+(k 0-(∑ i,Fin.init δ i)-k 0)=0
    abel
  · rintro ⟨total,eq⟩ i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [Fin.last_add_one,congrFun eq (Fin.last n)]
      simp only [routedChain,prefix_last]
      rw [Fin.sum_univ_castSucc] at total
      change (∑ i,Fin.init δ i)+δ (Fin.last n)=0 at total
      rw [eq_neg_of_add_eq_zero_right total]
      abel
    · rw [Fin.coeSucc_eq_succ,congrFun eq a.castSucc,congrFun eq a.succ]
      exact chain_read (Fin.init δ) (k 0) a

def cycleRoutingEquiv {n : ℕ} (δ : Fin (n+1)→TorusMode) (total : (∑ i,δ i)=0) :
    TorusMode ≃ {k : Fin (n+1)→TorusMode // cycleTransfers δ k} where
  toFun base := ⟨routedChain (Fin.init δ) base,(cycle_transfer_iff ..).mpr ⟨total,by simp [routedChain]⟩⟩
  invFun k := k.val 0
  left_inv _ := by simp [routedChain]
  right_inv k := Subtype.ext (((cycle_transfer_iff δ _).mp k.2).2.symm)

/-- Positive sums over all charged labels with the transfer constraints
reduce to precisely one independent momentum on a closed component.
If its total transfer is nonzero, its coefficient vanishes. -/
theorem sum_cycle_transfers {n : ℕ} (δ : Fin (n+1)→TorusMode) (F : (Fin (n+1)→TorusMode)→ℝ≥0∞) :
    (∑' k,if cycleTransfers δ k then F k else 0)=
      if (∑ i,δ i)=0 then ∑' base,F (routedChain (Fin.init δ) base) else 0 := by
  classical
  by_cases total : (∑ i,δ i)=0
  · rw [if_pos total]
    exact (tsum_subtype {k | cycleTransfers δ k} F).symm.trans
      ((cycleRoutingEquiv δ total).tsum_eq (fun k => F k.val)).symm
  · have void (k) : ¬cycleTransfers δ k := fun z => total ((cycle_transfer_iff δ k).mp z).1
    simp only [if_neg total,if_neg (void _),tsum_zero]

theorem sum_chain_transfers {n : ℕ} (δ : Fin n→TorusMode) (F : (Fin (n+1)→TorusMode)→ℝ≥0∞) :
    (∑' k,if chainTransfers δ k then F k else 0)=∑' base,F (routedChain δ base) := by
  classical
  exact (tsum_subtype {k | chainTransfers δ k} F).symm.trans
    ((chainRoutingEquiv δ).tsum_eq (fun k => F k.val)).symm


theorem edgeFlow_total {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E→V) (q : E→TorusMode) : (∑ v,edgeFlow src dst q v)=0 := by
  classical
  unfold edgeFlow
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  rw [sum_add_distrib]
  simp

/-- Reindex all mixed closed and open charged components simultaneously
in the presence of any nonnegative weight on all momenta. Cycles with
nonzero total transfer kill their whole term. -/
theorem sum_mixed_charged_transfers {C O : Type} (nc : C→ℕ) (no : O→ℕ)
    (δc : (c : C)→Fin (nc c+1)→TorusMode) (δo : (o : O)→Fin (no o)→TorusMode)
    (F : (((c : C)→Fin (nc c+1)→TorusMode)×((o : O)→Fin (no o+1)→TorusMode))→ℝ≥0∞) :
    let keep := fun (k : ((c : C)→Fin (nc c+1)→TorusMode)×((o : O)→Fin (no o+1)→TorusMode)) =>
      (∀ c,cycleTransfers (δc c) (k.1 c)) ∧ (∀ o,chainTransfers (δo o) (k.2 o))
    let reconstruct := fun (base : (C→TorusMode)×(O→TorusMode)) =>
      (fun c => routedChain (Fin.init (δc c)) (base.1 c),fun o => routedChain (δo o) (base.2 o))
    (∑' k,if keep k then F k else 0)=
      if ∀ c,(∑ i,δc c i)=0 then ∑' base,F (reconstruct base) else 0 := by
  classical
  intro keep reconstruct
  by_cases net : ∀ c,(∑ i,δc c i)=0
  · rw [if_pos net]
    let e : ((C→TorusMode)×(O→TorusMode)) ≃ {k // keep k} := {
      toFun := fun base => ⟨reconstruct base,fun c => ((cycleRoutingEquiv (δc c) (net c)) (base.1 c)).property,
        fun o => chain_read _ _⟩
      invFun := fun k => (fun c => k.1.1 c 0,fun o => k.1.2 o 0)
      left_inv := fun base => by ext <;> simp [reconstruct,routedChain]
      right_inv := fun k => by
        apply Subtype.ext
        apply Prod.ext
        · exact funext (fun c => (((cycle_transfer_iff (δc c) _).mp (k.2.1 c)).2).symm)
        · exact funext (fun o => (chain_unique (k.2.2 o)).symm) }
    calc
      _ = ∑' k,({z | keep z} : Set _).indicator F k := by
        apply tsum_congr; intro k
        by_cases hk : keep k <;> simp [Set.indicator,hk]
      _ = _ := (tsum_subtype {k | keep k} F).symm.trans (e.tsum_eq (fun k => F k.1)).symm
  · have void k : ¬keep k := fun hk => net (fun c => ((cycle_transfer_iff _ _).mp (hk.1 c)).1)
    simp only [if_neg net,if_neg (void _),tsum_zero]

end UV.WilsonCharge
