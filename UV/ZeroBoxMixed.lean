import UV.ZeroBoxModes

/-! One exact zero per selected incidence suffices. Each coordinate telescoping step retains all the other zeros, so the estimate is a product even for simultaneous soft transfers. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
variable {A : ℝ} {f : S × (L → V) → ℂ}

omit [MeasurableSpace S] [Fintype L] in
theorem all_soft (w : L → V → ℝ) (h : ∀ i p,0≤w i p)
    (U : Finset L) (hf : Mixed step U.card A f) (hA : 0≤A)
    (hz : ∀ i∈U,Cancels i (w i) f) (s : S) (q : L → V) :
    ‖f (s,q)‖ ≤ (4:ℝ)^U.card*A*∏ j∈U,w j (q j) := by
  induction U using Finset.induction_on generalizing A f q with
  | empty => simpa using hf.bound (s,q)
  | @insert i U hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hf ⊢
    rw [Finset.prod_insert hi,pow_succ]
    have hn : 0≤∏ j∈U,w j (q j) := Finset.prod_nonneg fun _ _ => h _ _
    by_cases hl : w i (q i)<1
    · obtain ⟨y,hy,he⟩ := hz i (Finset.mem_insert_self ..) (q i) hl
      let v := fun c => nudge (i,c) (y c)
      have hidden (D : Finset (Fin 4)) (j : L) (hj : j∈U) :
          (q+∑ c∈D,v c) j = q j := by
        have hji : j≠i := fun hji => hi (hji ▸ hj)
        rw [Pi.add_apply,Finset.sum_apply,Finset.sum_eq_zero (fun c _ => step_off _ _ hji c _),
          add_zero]
      let M := (4:ℝ)^U.card*(A*w i (q i)) * ∏ j∈U,w j (q j)
      have hu (D : Finset (Fin 4)) :
          ‖f (s,q+∑ c∈D,v c)-f (s,q)‖ ≤ D.card*M := by
        induction D using Finset.induction_on with
        | empty => simp
        | @insert c D hc hd =>
          let p := q+∑ j∈D,v j
          have ht := ih ((hf.2 (i,c) (y c)).mono (mul_le_mul_of_nonneg_left (hy c) hA))
            (mul_nonneg hA (h _ _)) (fun j hj =>
              (hz j (Finset.mem_insert_of_mem hj)).other (i:=i)
                (fun hji => hi (hji ▸ hj)) c _) p
          rw [Finset.prod_congr (show U=U from rfl) (show ∀ j∈U,w j (p j)=w j (q j) from
            fun j hj => congrArg (w j) (hidden D j hj))] at ht
          rw [Finset.sum_insert hc,add_comm (v c),←add_assoc,Finset.card_insert_of_notMem hc,
            Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ M]
          exact (norm_sub_le_norm_sub_add_norm_sub _ (f (s,p)) _).trans (add_le_add ht hd)
      have hv : ∑ c,v c=Pi.single i y := nudge_sum i y
      have ht := hu Finset.univ
      rw [hv,he s _ (by rw [Pi.add_apply,Pi.single_eq_same]),zero_sub,norm_neg,Finset.card_univ,
        Fintype.card_fin] at ht
      exact ht.trans_eq (by unfold M;push_cast;ring)
    have hk := hf.drop
    have he := ih hk hA (fun j hj => hz j (Finset.mem_insert_of_mem hj)) q
    refine he.trans ?_
    have hw : 1≤4*w i (q i) := by linarith
    exact (le_mul_of_one_le_left (by positivity) hw).trans_eq (by ring)

end UV.BoxLimit