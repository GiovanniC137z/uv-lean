import UV.ZeroBoxDerivedPencil

/-! Elementary jets of the interpolated action. The signs of the
primitive and the exact power of the interpolation parameter are
fixed at the operator level. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (q : L → V) (x : RootMomentum)

theorem momentum_zero : momentum q 0=0 := by
  have he := chart_sum 0 0
  rw [add_zero] at he
  exact (show momentum q 0=orderedPhotonChart 0 by simp [momentum,flux]).trans
    (add_left_cancel ((add_zero _).trans he)).symm

theorem suffix (a b : Multiset L) :
    incoming q (momentum q (a+b)) a=momentum q b := by
  unfold incoming momentum
  rw [flux_add,chart_sum,add_comm,add_sub_cancel_right]

def valueAt (a : Multiset L) (j : RootMomentum) (x : RootMomentum) : Mat :=
  if spatial u a then ctRoot H (chord u q j a) () x else 1

theorem valueAt_link (a b : Multiset L) :
    valueAt H u q a (momentum q b) x=link H u q x a b := by
  unfold valueAt link
  split_ifs <;> rfl

theorem valueAt_zero : valueAt H u q 0 0 x=H.symbol x.2 := by
  have he {d : ℕ} (hd : d=0) (w : Fin d → UnitVector Spatial) (j : Fin d → Spatial) :
      gradedWilsonMark H.symbol w 0 j x.2=H.symbol x.2 := by
    subst d
    simp [gradedWilsonMark,iteratedFDeriv_zero_apply]
  rw [valueAt,if_pos (by simp [spatial])]
  exact he (show (0:Multiset L).toList.length=0 by rw [Multiset.toList_zero];rfl)
    (dirs u (0:Multiset L).toList) (fun j => point (q (coord 0 j)))

variable [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem reached (i : RootMomentum) {a : Multiset L} (ha : a.Nodup) :
    incoming q i a∈targets q i :=
  Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩

theorem operator_step (r : ℝ) (i j : RootMomentum) {k : L} {ks : List L}
    (hn : (k::ks).Nodup) {l : Word L} (hl : l≠[]) :
    ctJet ((k::ks).map pulse) ((action H u q).operator m (fun _ => r) i j () x) 0 =
      if incoming q i (↑(k::ks))=j then factor u r (↑(k::ks)) l •
        valueAt H u q (↑(k::ks)) j x else 0 := by
  let a : Multiset L := ↑(k::ks)
  rw [List.map_cons,CTAction.operator_jet]
  have ht := series_jet (fun b => onContact (ι:=ι) u q i j b x) hn
  have hw := series_jet (fun b => hopContact H u q i j b x) hn
  change ctJet ((k::ks).map pulse) (series (fun b => onContact (ι:=ι) u q i j b x)) 0 +
    (r:ℂ) • ctJet ((k::ks).map pulse) (series (fun b => hopContact H u q i j b x)) 0=_
  rw [ht,hw]
  by_cases hij : incoming q i a=j
  · by_cases ha : spatial u a
    · dsimp only [a] at hij ha
      simp [onContact,hopContact,hij,ha,factor,hl,valueAt]
    dsimp only [a] at hij ha
    simp only [onContact,hopContact,hij,if_true,ha,if_false,smul_zero,add_zero,factor,hl,
      valueAt,ne_eq,not_false_eq_true,true_and]
    split_ifs <;> simp
  dsimp only [a] at hij
  simp only [onContact,hopContact,hij,if_false,smul_zero,add_zero]

theorem root_step (r : ℝ) {ks : List L} (hn : ks.Nodup) :
    ctJet (ks.map pulse) ((action H u q).hop (momentum q ks) 0 () x) 0 =
      factor u r ks [] • link H u q x ks 0 := by
  rw [←valueAt_link,momentum_zero]
  cases ks with
  | nil =>
    rw [List.map_nil,ctJet,CTAction.hop,CTContacts.unmarked ((action H u q).spatial _ _)]
    simp [momentum_zero,valueAt_zero,factor,spatial,action]
  | cons k ks =>
    rw [List.map_cons,CTAction.hop_jet]
    change ctJet ((k::ks).map pulse) (series
      (fun b => hopContact H u q (momentum q (↑(k::ks))) 0 b x)) 0=_
    rw [series_jet _ hn]
    simp only [hopContact,incoming,sub_self,if_true,factor,valueAt]
    split_ifs <;> simp_all

end UV.BoxLimit.Source
