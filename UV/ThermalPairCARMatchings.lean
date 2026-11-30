import UV.ThermalPairCARPairOrders
import UV.ContinueCompressedModesFockWick

/-! Labelled CAR matchings for the thermal occupation trace. Each positional
partner carries its exchange sign even when several letters have identical modes. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open UV.FermionWick Real Smeared
open scoped NNReal

def singles {α : Type*} (l : List α) := l.map Block.one

theorem slots_singles {α : Type*} (l : List α) : slots (singles l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa only [singles,List.map_cons,slots,List.flatMap_cons,fields,List.cons_append,List.nil_append,
      List.cons.injEq,true_and] using ih

private theorem cut_singles {α : Type*} (l : List α) (c : Cut α) (hc : c ∈ cuts (singles l)) :
    singles (slots c.rest) = c.rest := by
  induction l generalizing c with
  | nil => simp [singles,cuts] at hc
  | cons x l ih =>
    change c ∈ _ :: (cuts (singles l)).map _ at hc
    rcases List.mem_cons.mp hc with h|h
    · subst c
      change singles (slots (singles l)) = singles l
      rw [slots_singles]
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      change Block.one x :: singles (slots b.rest) = _
      rw [ih b hb]

private theorem neg_sum {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map fun x => -(f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,add_comm]

private theorem cut_partners {α : Type*} (s : α → Letter) (F : List Letter → ℂ) (a : α)
    (pre l : List α) :
    partnerSum F (s a) (pre.map s) (l.map s) =
      ((cuts (singles l)).map fun c => (c.sign:ℂ) * delta (s a) (s c.hit) *
        F ((pre ++ slots c.rest).map s)).sum := by
  induction l generalizing pre with
  | nil => simp [singles,cuts,partnerSum]
  | cons b l ih =>
    rw [List.map_cons,partnerSum,show pre.map s ++ [s b] = (pre++[b]).map s by simp,ih]
    have keep (c : Cut α) : slots (Block.one b :: c.rest) = b :: slots c.rest := rfl
    simp only [show singles (b::l) = Block.one b :: singles l from rfl,cuts,List.map_cons,
      List.sum_cons,List.map_map,Function.comp_def,Int.cast_one,one_mul,slots_singles,List.map_append,
      keep,Int.cast_neg,neg_mul,neg_sum,sub_eq_add_neg,List.map_cons,List.append_assoc,
      List.cons_append,List.nil_append]


/-- Equal-time thermal contraction of two ordered sharp letters, including its
actual Fermi population. The combinatorial edge supplies the exchange sign. -/
def thermalContraction (β d m : ℝ) (a b : Letter) : ℂ :=
  delta a b / (1 + rotation β d m a)

theorem wick_labelled_matchings {α : Type*} (β d m : ℝ) (s : α → Letter) (n : ℕ) (l : List α)
    (even : Even l.length) :
    wickValue β d m n (l.map s) =
      ((matchings n (singles l)).map (amplitude (fun x y => thermalContraction β d m (s x) (s y)))).sum := by
  induction n generalizing l with
  | zero => cases l <;> simp [wickValue,singles,matchings,amplitude]
  | succ n ih =>
    cases l with
    | nil => simp [wickValue,singles,matchings,amplitude]
    | cons a l =>
      have odd : Odd l.length := by simpa [Nat.even_add_one] using even
      rw [List.map_cons,wickValue,List.length_map,odd.neg_one_pow,neg_one_mul,sub_neg_eq_add]
      have cut := cut_partners s (wickValue β d m n) a [] l
      simp only [List.map_nil,List.nil_append] at cut
      rw [cut]
      change _ = ((matchings (n+1) (Block.one a :: singles l)).map _).sum
      rw [matchings,matching_children_sum]
      simp only [successors,List.map_map,Function.comp_def]
      rw [div_eq_mul_inv,←List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      have len := (cut_slots_perm (singles l) c hc).length_eq
      rw [slots_singles,List.length_cons] at len
      obtain ⟨k,hk⟩ := odd
      have ec : Even (slots c.rest).length := ⟨k,by omega⟩
      have small := ih (slots c.rest) ec
      rw [cut_singles l c hc] at small
      rw [small]
      simp only [edgeWeight,thermalContraction]
      ring

/-- Assigning the heat phase of each surviving occurrence to its
unique edge recovers the product of phases of the whole word. -/
theorem matching_phases {α : Type*} (h : α → ℂ) (c : α → α → ℂ) (n : ℕ)
    (l : List α) (es : List (Edge α)) (matching : es ∈ matchings n (singles l)) :
    amplitude (fun a b => h a * h b * c a b) es = (l.map h).prod * amplitude c es := by
  have perm := ((matching_uses_all n (singles l) es matching).map h).prod_eq
  rw [slots_singles] at perm
  rw [←perm]
  clear matching perm
  induction es with
  | nil => simp [amplitude,endpoints]
  | cons e es ih =>
    simp only [endpoints,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.prod_cons,
      amplitude] at ih ⊢
    rw [ih]
    unfold edgeWeight
    ring

/-- Absolute time of each occurrence along an ordered word, measured by the
remaining nonnegative gaps. Repeated letters retain their separate positions. -/
def stamp : List Timed → List Timed
  | [] => []
  | a :: w => (a.1,duration (a::w)) :: stamp w

theorem stamp_letters (w : List Timed) : (stamp w).map Prod.fst = w.map Prod.fst := by
  induction w <;> simp [stamp, *]

theorem stamp_phases (d m : ℝ) (w : List Timed) :
    ((stamp w).map fun a => heatPhase d m a.1 a.2).prod = phases d m w := by
  induction w <;> simp [phases,stamp, *]

def timedContraction (β d m : ℝ) (a b : Timed) : ℂ :=
  heatPhase d m a.1 a.2 * heatPhase d m b.1 b.2 * thermalContraction β d m a.1 b.1

/-- Each ordered edge is the actual physical split trace at its time
difference, with the Fermi exchange sign accounted for by its matching. -/
theorem timed_contraction_trace {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (a b : Letter) (t u : ℝ≥0) (hu : u≤t) (ht : (t:ℝ)≤β) :
    timedContraction β d m (a,t) (b,u) =
      splitTrace (show 0≤(t:ℝ)-u from sub_nonneg.mpr hu)
        (show (t:ℝ)-u≤β from (sub_le_self _ u.property).trans ht) d m (operator a) (operator b) := by
  have eq : gibbs β d m (operator a * operator b) = thermalContraction β d m a b := by
    have e := thermal_word_wick hβ hd hm 2 [a,b] (by simp)
    simpa [thermalContraction,word,wickValue,partnerSum] using e
  rw [timedContraction,operator,split_mode]
  change _ = _ * gibbs β d m (operator a * operator b)
  rw [eq]
  by_cases h : a.1 ≠ b.1 ∧ a.2=b.2
  · obtain ⟨aa,i⟩ := a
    obtain ⟨bb,j⟩ := b
    obtain ⟨diff,rfl⟩ := h
    cases aa <;> cases bb <;> try contradiction
    all_goals
      congr 1
      simp only [heatPhase,Bool.false_eq_true,if_false,if_true,←Complex.ofReal_mul,←exp_add]
      congr 2
      ring
  · simp only [thermalContraction,delta,if_neg h,zero_div,mul_zero]

/-- The ordered physical finite even word equals the sum of its labelled
perfect matchings with the time factor allocated to each edge. -/
theorem ordered_trace_matchings {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (w : List Timed) (time : (duration w:ℝ)≤β) (even : Even w.length) :
    (∑' z : JointOccupation, ((freeHeat (sub_nonneg.mpr time) d m * operatorWord d m w) (ket z)) z) /
      (partition β d m:ℂ) =
        ((matchings w.length (singles (stamp w))).map (amplitude (timedContraction β d m))).sum := by
  have el : Even (stamp w).length := by
    have := congrArg List.length (stamp_letters w)
    simp only [List.length_map] at this
    rwa [this]
  rw [ordered_word_wick hβ hd hm w time,←stamp_letters,wick_labelled_matchings β d m Prod.fst _ _ el,
    ←stamp_phases,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro es hes
  exact (matching_phases (fun a : Timed => heatPhase d m a.1 a.2)
    (fun a b : Timed => thermalContraction β d m a.1 b.1) _ _ es hes).symm

end UV.ThermalPair.CARTrace
