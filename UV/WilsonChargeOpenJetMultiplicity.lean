import UV.WilsonChargeOpenJets

/-! Exact multiplicities of the ordered placements in the inverse charge
derivatives. Equal compositions retain all distinct labelled derivatives. -/
namespace UV.WilsonCharge

private def predecessors : List ℕ → List (List ℕ)
  | [] => []
  | j::w => (if j=1 then w else (j-1)::w)::(predecessors w).map (List.cons j)

private theorem count_if {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (x y : α) (l : List α) :
    (y::l).count x=(if y=x then 1 else 0)+l.count x := by
  by_cases eq : y=x <;> simp [eq,Nat.add_comm]

private theorem cons_count (k j : ℕ) (s : List (List ℕ)) (t : List ℕ) :
    (s.map (List.cons k)).count (j::t)=if k=j then s.count t else 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,count_if]
    by_cases e : k=j
    · subst k
      simp only [true_and,List.cons.injEq] at ih ⊢
      rw [ih,count_if]
      simp
    · simp [e,ih]

private theorem count_empty_map (k : ℕ) (s : List (List ℕ)) :
    (s.map (List.cons k)).count []=0 :=
  List.count_eq_zero_of_not_mem (by simp)

/-- Transposing one labelled derivative gives exactly one predecessor per
visit. Coincident results of deletion are counted separately. -/
private theorem transpose_step (v w : List ℕ) (hv : ∀ j∈v,0<j) (hw : ∀ j∈w,0<j) :
    (openMarkStep v).count w=(predecessors w).count v := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => simp [openMarkStep,predecessors]
    | cons j w =>
      by_cases h : j=1
      · simp [h,openMarkStep,predecessors,count_if,count_empty_map]
      · simp [h,Ne.symm h,openMarkStep,predecessors,count_empty_map]
  | cons k v ih =>
    cases w with
    | nil => simp [openMarkStep,predecessors,count_empty_map]
    | cons j w =>
      have hk : 0<k := hv _ List.mem_cons_self
      have hj : 0<j := hw _ List.mem_cons_self
      have recu := ih w (fun t ht => hv _ (List.mem_cons_of_mem _ ht))
        (fun t ht => hw _ (List.mem_cons_of_mem _ ht))
      simp only [openMarkStep,predecessors,count_if,cons_count,List.cons.injEq]
      by_cases first : j=1
      · subst j
        simp [hk.ne',eq_comm,recu]
      · simp [first,List.cons.injEq,recu,eq_comm]
        by_cases a : j=k+1 ∧ v=w
        · have b : k=j-1 ∧ v=w := ⟨by omega,a.2⟩
          rw [if_pos a,if_pos b]
        · have b : ¬(k=j-1 ∧ v=w) := by rintro ⟨rfl,rfl⟩; exact a ⟨by omega,rfl⟩
          rw [if_neg a,if_neg b]

private theorem indicator_sum {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (x : α) (w : List α) :
    (w.map (fun t => if x=t then 1 else 0)).sum=w.count x := by
  induction w with
  | nil => simp
  | cons i w ih => rw [List.map_cons,List.sum_cons,count_if,ih]; simp only [eq_comm]

private theorem swap_counts {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : List α) :
    (a.map (fun x => b.count x)).sum=(b.map (fun x => a.count x)).sum := by
  induction a with
  | nil => simp
  | cons i a ih =>
    simp only [List.map_cons,List.sum_cons,count_if,List.sum_map_add,indicator_sum,ih]

private theorem next_count (p : ℕ) (w : List ℕ) (hw : ∀ j∈w,0<j) :
    (openMarkWords (p+1)).count w=((predecessors w).map (fun v => (openMarkWords p).count v)).sum := by
  rw [openMarkWords,List.count_flatMap,←swap_counts]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact transpose_step v w (open_mark_degree hv).2 hw

private def lowerVisitData : List ℕ→List (List ℕ×ℕ)
  | [] => []
  | j::w => ((if j=1 then w else (j-1)::w),j)::(lowerVisitData w).map
      (fun q => (j::q.1,q.2))

private theorem lower_lists (w : List ℕ) :
    (lowerVisitData w).map Prod.fst=predecessors w ∧ (lowerVisitData w).map Prod.snd=w := by
  induction w with
  | nil => simp [lowerVisitData,predecessors]
  | cons j w ih =>
    simp only [lowerVisitData,List.map_cons,List.map_map,predecessors,Function.comp_def]
    constructor
    · rw [←ih.1,List.map_map]; rfl
    · exact congrArg (List.cons j) ih.2

def openVisitFactorials (w : List ℕ) : ℕ := (w.map Nat.factorial).prod

theorem open_visit_factorials_pos (w : List ℕ) : 0<openVisitFactorials w := by
  induction w with
  | nil => decide
  | cons j w ih => exact Nat.mul_pos (Nat.factorial_pos j) ih

private theorem lower_data {w : List ℕ} (hw : ∀ j∈w,0<j) {q : List ℕ×ℕ} (hq : q∈lowerVisitData w) :
    (∀ j∈q.1,0<j) ∧ q.1.sum+1=w.sum ∧ openVisitFactorials w=openVisitFactorials q.1*q.2 := by
  induction w generalizing q with
  | nil => simp [lowerVisitData] at hq
  | cons j w ih =>
    have hj := hw j List.mem_cons_self
    have tail (t) (ht : t∈w) := hw t (List.mem_cons_of_mem _ ht)
    rcases List.mem_cons.mp hq with rfl | hm
    · by_cases one : j=1
      · subst j; simpa [openVisitFactorials,Nat.add_comm] using tail
      · have pred : j-1+1=j := by omega
        have fac : j.factorial=(j-1).factorial*j := by
          calc j.factorial=(j-1+1).factorial := congrArg Nat.factorial pred.symm
               _ = _ := by rw [Nat.factorial_succ,pred,Nat.mul_comm]
        simp only [if_neg one,List.sum_cons,openVisitFactorials,List.map_cons,List.prod_cons,fac]
        refine ⟨fun t ht => ?_,by omega,by ring⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · omega
        · exact tail t ht
    · obtain ⟨⟨v,s⟩,hv,rfl⟩ := List.mem_map.mp hm
      obtain ⟨pos,sum,f⟩ := ih tail hv
      change v.sum+1=w.sum at sum
      refine ⟨fun t ht => ?_,by simp only [List.sum_cons]; omega,?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact hj
        · exact pos t ht
      · change j.factorial*openVisitFactorials w=(j.factorial*openVisitFactorials v)*s
        rw [f,Nat.mul_assoc]

/-- Division-free multiplicity of each ordered positive composition of
the real charge order. This includes the unique empty order-zero word. -/
theorem open_mark_count_factorials (p : ℕ) (w : List ℕ) (hd : w.sum=p)
    (hw : ∀ j∈w,0<j) : (openMarkWords p).count w*openVisitFactorials w=p.factorial := by
  induction p generalizing w with
  | zero =>
    cases w with
    | nil => simp [openMarkWords,openVisitFactorials]
    | cons j w =>
      have hj := hw _ List.mem_cons_self
      simp only [List.sum_cons] at hd
      omega
  | succ p ih =>
    let count := fun v => (openMarkWords p).count v
    let f := openVisitFactorials w
    have mass (q : List ℕ×ℕ) (hq : q∈lowerVisitData w) : count q.1*f=p.factorial*q.2 := by
      obtain ⟨pos,degree,fac⟩ := lower_data hw hq
      change _*openVisitFactorials w=_
      rw [fac,←Nat.mul_assoc,ih q.1 (by omega) pos]
    rw [next_count p w hw,←(lower_lists w).1,List.map_map]
    change ((lowerVisitData w).map (fun q => count q.1)).sum*f=_
    rw [←List.sum_map_mul_right]
    calc
      _ = ((lowerVisitData w).map (fun q => p.factorial*q.2)).sum :=
        congrArg List.sum (List.map_congr_left mass)
      _ = p.factorial*((lowerVisitData w).map Prod.snd).sum := List.sum_map_mul_left ..
      _ = _ := by rw [(lower_lists w).2,hd,Nat.factorial_succ,Nat.mul_comm]

/-- The support consists of all ordered positive compositions, including
the empty composition at zero. -/
theorem mem_open_mark_words_iff (w : List ℕ) (p : ℕ) :
    w∈openMarkWords p ↔ w.sum=p ∧ ∀ j∈w,0<j := by
  refine ⟨open_mark_degree,fun ⟨hd,hw⟩ => List.count_pos_iff.mp ?_⟩
  have eq := open_mark_count_factorials p w hd hw
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,zero_mul] at eq
  exact (Nat.factorial_ne_zero p) eq.symm

theorem open_mark_count (w : List ℕ) (p : ℕ) (hd : w.sum=p) (hw : ∀ j∈w,0<j) :
    (openMarkWords p).count w=p.factorial/openVisitFactorials w := by
  rw [←open_mark_count_factorials p w hd hw,Nat.mul_div_cancel _ (open_visit_factorials_pos w)]

private theorem transfer_count {α : Type*} (w : α) {a b : BEq α}
    [@LawfulBEq α a] [@LawfulBEq α b] (s : List α) :
    @List.count α a w s=@List.count α b w s := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    by_cases e : v=w
    · subst v; simpa only [List.count_cons_self] using congrArg (·+1) ih
    · exact (@List.count_cons_of_ne α a _ v w e s).trans (ih.trans (@List.count_cons_of_ne α b _ v w e s).symm)

/-- The signed operator derivatives group by ordered positive compositions
with one explicit multinomial coefficient per distinct ordered word. -/
theorem grouped_open_mark_sum {E : Type*} [NormedRing E] (R : E) (A : ℕ→E) (D : E) (p : ℕ) :
    ((openMarkWords p).map (openMarkedWord R A D)).sum=
      ∑ w∈(openMarkWords p).toFinset,(p.factorial/openVisitFactorials w) • openMarkedWord R A D w := by
  rw [Finset.sum_list_map_count]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hd,hpos⟩ := open_mark_degree (List.mem_toFinset.mp hw)
  apply congrArg (fun n : ℕ => n • openMarkedWord R A D w)
  exact (transfer_count w (a:=instBEqOfDecidableEq) (b:=inferInstance) (openMarkWords p)).trans (open_mark_count w p hd hpos)

/-- Every abstract mathlib composition occurs in the concrete inverse
derivative with precisely the ordering of its block list. -/
theorem open_mark_composition_support (p : ℕ) :
    (openMarkWords p).toFinset=Finset.univ.image (@Composition.blocks p) := by
  ext w
  simp only [List.mem_toFinset,mem_open_mark_words_iff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hd,hw⟩
    exact ⟨⟨w,fun {i} hi => hw i hi,hd⟩,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c.blocks_sum,fun _ h => c.blocks_pos h⟩

theorem sum_open_compositions {E : Type*} [NormedRing E] (R : E) (A : ℕ→E) (D : E) (p : ℕ) :
    ((openMarkWords p).map (openMarkedWord R A D)).sum=
      ∑ c : Composition p,(p.factorial/openVisitFactorials c.blocks) • openMarkedWord R A D c.blocks := by
  rw [grouped_open_mark_sum,open_mark_composition_support,Finset.sum_image]
  exact fun _ _ _ _ eq => Composition.ext eq

/-- Once the pth derivative is divided by p!, an ordered composition
contributes exactly the reciprocal of the factorials of its own visit orders. -/
theorem normalized_open_mark_sum {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (R : E) (A : ℕ→E) (D : E) (p : ℕ) :
    (p.factorial:ℝ)⁻¹ • ((openMarkWords p).map (openMarkedWord R A D)).sum=
      ∑ c : Composition p,(openVisitFactorials c.blocks:ℝ)⁻¹ • openMarkedWord R A D c.blocks := by
  rw [sum_open_compositions,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let k := p.factorial/openVisitFactorials c.blocks
  have hpos (j : ℕ) (hj : j∈c.blocks) := c.blocks_pos hj
  have hk : k*openVisitFactorials c.blocks=p.factorial := by
    rw [show k=(openMarkWords p).count c.blocks from (open_mark_count c.blocks p c.blocks_sum hpos).symm]
    exact open_mark_count_factorials p c.blocks c.blocks_sum hpos
  have hr : (k:ℝ)*(openVisitFactorials c.blocks:ℝ)=(p.factorial:ℝ) := by exact_mod_cast hk
  have d : (openVisitFactorials c.blocks:ℝ)≠0 := by exact_mod_cast (open_visit_factorials_pos c.blocks).ne'
  have n : (p.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  apply congrArg (· • openMarkedWord R A D c.blocks)
  change (p.factorial:ℝ)⁻¹*(k:ℝ)=(openVisitFactorials c.blocks:ℝ)⁻¹
  field_simp [n,d]
  linarith

noncomputable section
open MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

/-- Exact ordered-composition multiplicities for the actual full charged
propagator derivatives, valid for every order and every real charge. -/
theorem physical_open_composition_jets {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (hh : ∀ j,1≤h j) {X : Fin 4→Bool→Torus→ℝ}
    (meas : ∀ j o,Measurable (X j o))
    (mom : ∀ j o (n : ℕ),MemLp (fun x => |X j o x|^n) 2 normalizedTorusVolume)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j)))
    (p : ℕ) (e : ℝ) :
    let A := openHopMark (m:=m) (w:=w) h meas mom
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom
    let D := principalDivision hm hw
    iteratedDeriv p (fun t => R t*D) e=
      ∑ c : Composition p,(p.factorial/openVisitFactorials c.blocks) •
        openMarkedWord (R e) (fun j => A j e) D c.blocks :=
  (physical_open_ordered_jets hm hw h hh meas mom rev p e).trans (sum_open_compositions ..)

end
end UV.WilsonCharge
