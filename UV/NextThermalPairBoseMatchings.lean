import UV.ThermalPairCARMatchings
import UV.ThermalPairReadoutWick

/-! Labelled positional Bose pairings for the very photon Wick recurrence
used by the physical magnetic source. The matching list is the same
positional perfect-matching enumeration as for CAR, with exchange signs
removed from the bosonic edge weights. -/

noncomputable section
namespace UV.ThermalPair.PhotonTrace
open UV.FermionWick

def unsignedAmplitude {α : Type*} (C : α → α → ℂ) (es : List (Edge α)) : ℂ :=
  (es.map (fun e => C e.first e.second)).prod

def thermalContraction (β d : ℝ) (a b : Letter) : ℂ :=
  delta a b/(1-rotation β d a)

private theorem unsigned_children {α γ : Type*} (ps : List (Edge α × γ))
    (L : γ → List (List (Edge α))) (C : α → α → ℂ) :
    ((ps.flatMap (fun p => (L p.2).map (p.1::·))).map (unsignedAmplitude C)).sum =
      (ps.map (fun p => C p.1.first p.1.second*((L p.2).map (unsignedAmplitude C)).sum)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    congr 1
    simp only [List.map_map,Function.comp_def,unsignedAmplitude,List.map_cons,List.prod_cons]
    induction L p.2 with
    | nil => simp
    | cons x xs ih => simp [ih,mul_add,unsignedAmplitude]

private theorem cut_singles {α : Type*} (l : List α) (c : Cut α)
    (hc : c ∈ cuts (CARTrace.singles l)) : CARTrace.singles (slots c.rest)=c.rest := by
  induction l generalizing c with
  | nil => simp [CARTrace.singles,cuts] at hc
  | cons a l ih =>
    change c ∈ _ :: (cuts (CARTrace.singles l)).map _ at hc
    rcases List.mem_cons.mp hc with h|h
    · subst c
      change CARTrace.singles (slots (CARTrace.singles l))=CARTrace.singles l
      rw [CARTrace.slots_singles]
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      change Block.one a :: CARTrace.singles (slots b.rest)=_
      rw [ih b hb]

private theorem cut_partners {α : Type*} (s : α → Letter) (F : List Letter → ℂ)
    (a : α) (pre l : List α) :
    partnerSum F (s a) (pre.map s) (l.map s)=
      ((cuts (CARTrace.singles l)).map (fun c =>
        delta (s a) (s c.hit)*F ((pre++slots c.rest).map s))).sum := by
  induction l generalizing pre with
  | nil => simp [CARTrace.singles,cuts,partnerSum]
  | cons b l ih =>
    rw [List.map_cons,partnerSum,show pre.map s++[s b]=(pre++[b]).map s by simp,ih]
    have keep (c : Cut α) : slots (Block.one b::c.rest)=b::slots c.rest := rfl
    simp only [show CARTrace.singles (b::l)=Block.one b::CARTrace.singles l from rfl,
      cuts,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,CARTrace.slots_singles,
      List.map_append,keep,List.map_cons,List.append_assoc,List.cons_append,List.nil_append]

/-- The physical thermal Bose recurrence is exactly its finite positional
perfect-matching sum, with no distinct-mode assumption. -/
theorem wick_labelled_matchings {α : Type*} (β d : ℝ) (s : α → Letter)
    (n : ℕ) (l : List α) :
    wickValue β d n (l.map s)=
      ((matchings n (CARTrace.singles l)).map
        (unsignedAmplitude (fun x y => thermalContraction β d (s x) (s y)))).sum := by
  induction n generalizing l with
  | zero => cases l <;> simp [wickValue,CARTrace.singles,matchings,unsignedAmplitude]
  | succ n ih =>
    cases l with
    | nil => simp [wickValue,CARTrace.singles,matchings,unsignedAmplitude]
    | cons a l =>
      rw [List.map_cons,wickValue]
      have cut := cut_partners s (wickValue β d n) a [] l
      simp only [List.map_nil,List.nil_append] at cut
      rw [cut]
      change _=((matchings (n+1) (Block.one a::CARTrace.singles l)).map _).sum
      rw [matchings,unsigned_children]
      simp only [successors,List.map_map,Function.comp_def]
      rw [div_eq_mul_inv,←List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      have small := ih (slots c.rest)
      rw [cut_singles l c hc] at small
      rw [small]
      unfold thermalContraction
      ring

/-- Allocation of one heat phase to each occurrence preserves every
positional Bose matching, including repeated identical mode labels. -/
theorem unsigned_matching_phases {α : Type*} (h : α → ℂ) (C : α → α → ℂ)
    (n : ℕ) (l : List α) (es : List (Edge α))
    (matching : es ∈ matchings n (CARTrace.singles l)) :
    unsignedAmplitude (fun a b => h a*h b*C a b) es=
      (l.map h).prod*unsignedAmplitude C es := by
  have hp := ((matching_uses_all n (CARTrace.singles l) es matching).map h).prod_eq
  rw [CARTrace.slots_singles] at hp
  rw [←hp]
  clear hp matching
  induction es with
  | nil => simp [unsignedAmplitude,endpoints]
  | cons e es ih =>
    simp only [endpoints,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.prod_cons,
      unsignedAmplitude] at ih ⊢
    rw [ih]
    ring

/-- Remaining heat time labels each occurrence, rather than its physical
mode. Equal insertions at different positions therefore remain distinct. -/
def stamp : List Timed → List Timed
  | [] => []
  | a::w => (a.1,duration (a::w))::stamp w

theorem stamp_letters (w : List Timed) : (stamp w).map Prod.fst=w.map Prod.fst := by
  induction w <;> simp [stamp, *]

theorem stamp_phases (d : ℝ) (w : List Timed) :
    ((stamp w).map (fun a => heatPhase d a.1 a.2)).prod=phases d w := by
  induction w <;> simp [phases, stamp, *]

def timedContraction (β d : ℝ) (a b : Timed) : ℂ :=
  heatPhase d a.1 a.2*heatPhase d b.1 b.2*thermalContraction β d a.1 b.1

theorem phased_wick_matchings (β d : ℝ) (w : List Timed) :
    phases d w*wickValue β d w.length (w.map Prod.fst)=
      ((matchings w.length (CARTrace.singles (stamp w))).map
        (unsignedAmplitude (timedContraction β d))).sum := by
  rw [←stamp_letters,wick_labelled_matchings,←stamp_phases,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro es hes
  exact (unsigned_matching_phases (fun a : Timed => heatPhase d a.1 a.2)
    (fun a b : Timed => thermalContraction β d a.1 b.1) _ _ es hes).symm

/-- The full magnetic readout is a finite sum over its sharp creation
choices and all positional Bose pairings. This is the actual source
Wick value, not an assigned graph expansion. -/
theorem readout_wick_matchings (β d r : ℝ) (w : List TimedReadout) :
    readoutWick β d r w=(readoutScale d r w:ℂ)*
      ((sharpWords w).map (fun l =>
        ((matchings l.length (CARTrace.singles (stamp l))).map
          (unsignedAmplitude (timedContraction β d))).sum)).sum := by
  unfold readoutWick
  congr 1
  apply congrArg List.sum
  exact List.map_congr_left (fun l _ => phased_wick_matchings β d l)

end UV.ThermalPair.PhotonTrace
