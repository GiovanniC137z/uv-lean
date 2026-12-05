import UV.NextThermalPairBoseMatchings
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Group the two oscillator choices at each endpoint into independent
choices on the actual positional photon pairs. This finite algebraic
identity precedes Fourier transformation: it retains both time orderings
of each real magnetic line. -/

noncomputable section
open Classical
namespace UV.ThermalPair.PhotonTrace
open UV.FermionWick

private theorem endpoints_len {α : Type*} (es : List (Edge α)) :
    (endpoints es).length=es.length*2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [endpoints,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

def matchingEndpoint {n : ℕ} (es : List (Edge (Fin n))) (x : Fin es.length × Bool) : Fin n :=
  if x.2 then (es.get x.1).first else (es.get x.1).second

/-- The endpoint occurrences of a positional perfect matching give an
actual bijection with its edge labels times its two endpoint slots. -/
def matchingEndpointEquiv {n : ℕ} (es : List (Edge (Fin n)))
    (hm : es∈matchings n (CARTrace.singles (List.ofFn (fun i : Fin n => i)))) :
    (Fin es.length × Bool) ≃ Fin n := by
  have hp := matching_uses_all _ _ es hm
  rw [CARTrace.slots_singles] at hp
  have surj : Function.Surjective (matchingEndpoint es) := by
    intro i
    have hi : i∈endpoints es := hp.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨e,he,hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact ⟨(j,true),rfl⟩
    · exact ⟨(j,false),rfl⟩
  have hc : Fintype.card (Fin es.length × Bool)=Fintype.card (Fin n) := by
    simpa only [endpoints_len,List.length_ofFn,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using hp.length_eq
  exact Equiv.ofBijective (matchingEndpoint es)
    ⟨(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mpr surj,surj⟩

/-- Colorings of source occurrences are exactly independent pairs of
colorings at each contracted edge. -/
def matchingColorEquiv {n : ℕ} (es : List (Edge (Fin n)))
    (hm : es∈matchings n (CARTrace.singles (List.ofFn (fun i : Fin n => i)))) :
    (Fin n → Bool) ≃ (Fin es.length → Bool × Bool) := by
  let E := matchingEndpointEquiv es hm
  let encode := fun (f : Fin n → Bool) (e : Fin es.length) => (f (E (e,true)),f (E (e,false)))
  let decode := fun (f : Fin es.length → Bool × Bool) (i : Fin n) =>
    if (E.symm i).2 then (f (E.symm i).1).1 else (f (E.symm i).1).2
  refine { toFun := encode,invFun := decode,left_inv := ?_,right_inv := ?_ }
  · intro f
    funext i
    obtain ⟨⟨e,b⟩,rfl⟩ := E.surjective i
    cases b <;> simp [encode,decode]
  · intro f
    funext e
    simp [encode,decode]

/-- At each fixed positional matching the entire sum of sharp oscillator
choices factors into the product of the grouped two-point lines. -/
theorem matching_color_sum {n : ℕ} (es : List (Edge (Fin n)))
    (hm : es∈matchings n (CARTrace.singles (List.ofFn (fun i : Fin n => i))))
    (K : Fin n → Fin n → Bool → Bool → ℂ) :
    (∑ b : Fin n → Bool,∏ e : Fin es.length,
      K (es.get e).first (es.get e).second (b (es.get e).first) (b (es.get e).second))=
      ∏ e : Fin es.length,∑ a : Bool,∑ b : Bool,K (es.get e).first (es.get e).second a b := by
  let E := matchingColorEquiv es hm
  have reindex := E.sum_comp (fun b => ∏ e : Fin es.length,
    K (es.get e).first (es.get e).second (b e).1 (b e).2)
  have hval (b : Fin n → Bool) :
      (∏ e : Fin es.length,K (es.get e).first (es.get e).second (E b e).1 (E b e).2)=
      ∏ e : Fin es.length,K (es.get e).first (es.get e).second (b (es.get e).first) (b (es.get e).second) := rfl
  simp_rw [hval] at reindex
  rw [reindex,←Fintype.prod_sum (fun (e : Fin es.length) (b : Bool × Bool) =>
    K (es.get e).first (es.get e).second b.1 b.2)]
  apply Finset.prod_congr rfl
  intro e _
  exact Fintype.sum_prod_type _

end UV.ThermalPair.PhotonTrace
