import UV.PauliFierzSelect

/-! Pointwise algebra on finite configurations and permutation covariance of the spectator coordinates. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {E:Type} [AddCommMonoid E]

theorem pick_linear {D:Type} [AddCommMonoid D] (L:E→+D) (F:Place→E) (x:Config) :
    L (pick F x)=pick (fun z=>L (F z)) x := by
  induction x generalizing F with
  | nil=>simp [pick]
  | cons k x ih=>rw [pick,pick,map_add,ih]

theorem pick_add (F G:Place→E) (x:Config) :
    pick (fun z=>F z+G z) x=pick F x+pick G x := by
  induction x generalizing F G with
  | nil=>simp [pick]
  | cons k x ih=>
    simp only [pick]
    rw [ih,add_add_add_comm]

theorem pick_sub {D:Type} [AddCommGroup D] (F G:Place→D) (x:Config) :
    pick (fun z=>F z-G z) x=pick F x-pick G x := by
  induction x generalizing F G with
  | nil=>simp [pick]
  | cons k x ih=>
    simp only [pick]
    rw [ih,sub_add_sub_comm]

theorem pick_congr {F G:Place→E} {x:Config}
    (h:∀ z:Place,(z.1::z.2).Perm x→F z=G z) : pick F x=pick G x := by
  induction x generalizing F G with
  | nil=>rfl
  | cons k x ih=>
    rw [pick,pick,h (k,x) (List.Perm.refl _)]
    exact congrArg (_+·) (ih (fun z e=>h (z.1,k::z.2)
      ((List.Perm.swap k z.1 z.2).trans (e.cons k))))

theorem pick_perm {x y:Config} (e:x.Perm y) {F:Place→E}
    (h:∀ k (a b:Config),a.Perm b→F (k,a)=F (k,b)) : pick F x=pick F y := by
  induction e generalizing F with
  | nil=>rfl
  | cons k p ih=>
    rw [pick,pick,h k _ _ p]
    exact congrArg (_+·) (ih (fun j a b w=>h j _ _ (w.cons k)))
  | swap k j l=>
    simp only [pick]
    rw [←add_assoc,add_comm (F (j,k::l)),add_assoc]
    have a:(fun z:Place=>F (z.1,j::k::z.2))=(fun z=>F (z.1,k::j::z.2)) :=
      funext fun z=>h _ _ _ (List.Perm.swap k j z.2)
    rw [a]
  | trans _ _ i j=>exact (i h).trans (j h)

end UV.PauliFierz
