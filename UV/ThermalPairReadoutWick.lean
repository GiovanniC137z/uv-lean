import UV.ThermalPairPhotonFourier

/-! All finite ordered words of the real standing magnetic readouts.
Resolving each readout into its two sharp rows uses finite sums. Every
summand is evaluated in the full Gibbs state. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Smeared
open scoped NNReal

abbrev TimedReadout := MaxwellMode × ℝ≥0

def readoutDuration (w : List TimedReadout) : ℝ≥0 := (w.map Prod.snd).sum

def readoutWord {d : ℝ} (hd : 0<d) (m r : ℝ) (w : List TimedReadout) : Op :=
  (w.map (fun a => magneticReadout hd r a.1*freeHeat a.2.property d m)).prod

def readoutScale (d r : ℝ) (w : List TimedReadout) : ℝ :=
  (w.map (fun a => magneticAmplitude d r a.1)).prod

def sharpWords : List TimedReadout → List (List Timed)
  | [] => [[]]
  | a::w => (sharpWords w).map (fun l => ((false,a.1),a.2)::l) ++
      (sharpWords w).map (fun l => ((true,a.1),a.2)::l)

theorem sharpWords_duration {w : List TimedReadout} {l : List Timed} (h : l∈sharpWords w) :
    duration l=readoutDuration w := by
  induction w generalizing l with
  | nil =>
    have : l=[] := by simpa [sharpWords] using h
    subst l
    rfl
  | cons a w ih =>
    simp only [sharpWords,List.mem_append,List.mem_map] at h
    rcases h with ⟨l,hl,rfl⟩|⟨l,hl,rfl⟩ <;>
      exact congrArg (a.2+·) (ih hl)

private theorem sum_prepend {d : ℝ} (hd : 0<d) (m : ℝ) (a : Timed) (l : List (List Timed)) :
    (ladder hd a.1*freeHeat a.2.property d m)*(l.map (operatorWord hd m)).sum =
      (l.map (fun w => operatorWord hd m (a::w))).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,ih]
    rfl

/-- Exact finite expansion using the same magnetic amplitude at each
position regardless of whether the oscillator is raised or lowered. -/
theorem readout_word_expand {d : ℝ} (hd : 0<d) (m r : ℝ) (w : List TimedReadout) :
    readoutWord hd m r w =
      (readoutScale d r w:ℂ) • ((sharpWords w).map (operatorWord hd m)).sum := by
  induction w with
  | nil => simp [readoutWord,readoutScale,sharpWords,operatorWord]
  | cons a w ih =>
    change (magneticReadout hd r a.1*freeHeat a.2.property d m)*readoutWord hd m r w=
      (↑(magneticAmplitude d r a.1*readoutScale d r w):ℂ) •
        ((sharpWords (a::w)).map (operatorWord hd m)).sum
    rw [ih,magneticReadout,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
      smul_smul,mul_comm (readoutScale d r w:ℂ),Complex.ofReal_mul]
    congr 1
    rw [add_mul,add_mul]
    simp only [sharpWords,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    rw [←sum_prepend hd m ((false,a.1),a.2),←sum_prepend hd m ((true,a.1),a.2)]
    rfl

/-- The scalar of the full readout word is the finite sum of the
multimode contractions with their Euclidean phases. -/
def readoutWick (β d r : ℝ) (w : List TimedReadout) : ℂ :=
  (readoutScale d r w:ℂ)*((sharpWords w).map
    (fun l => phases d l*wickValue β d l.length (l.map Prod.fst))).sum

private theorem sum_summable {α ι : Type*} (f : α → ι → ℂ) (l : List α)
    (h : ∀ a∈l, Summable (f a)) :
    Summable (fun z => (l.map (fun a => f a z)).sum) ∧
      (∑' z, (l.map (fun a => f a z)).sum)=(l.map (fun a => ∑' z,f a z)).sum := by
  induction l with
  | nil => exact ⟨summable_zero,tsum_zero⟩
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    obtain ⟨hs,eq⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨ha.add hs,by rw [ha.tsum_add hs,eq]⟩

theorem ordered_readout_wick {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (r : ℝ) (w : List TimedReadout) (h : (readoutDuration w:ℝ)≤β) :
    let f := fun z : JointOccupation => ((freeHeat (sub_nonneg.mpr h) d m*
      readoutWord hd m r w) (ket z)).val z
    Summable (fun z => ‖f z‖) ∧ (∑' z,f z)/(CARTrace.partition β d m:ℂ)=readoutWick β d r w := by
  intro f
  let H := freeHeat (sub_nonneg.mpr h) d m
  let g (l : List Timed) (z : JointOccupation) := ((H*operatorWord hd m l) (ket z)).val z
  let Z : ℂ := CARTrace.partition β d m
  have hz : Z≠0 := Complex.ofReal_ne_zero.mpr (CARTrace.partition_pos hβ hd hm).ne'
  have branch (l : List Timed) (hl : l∈sharpWords w) :
      Summable (fun z => ‖g l z‖) ∧
      (∑' z,g l z)=Z*(phases d l*wickValue β d l.length (l.map Prod.fst)) := by
    have time : (duration l:ℝ)≤β := by rw [sharpWords_duration hl]; exact h
    have eq := ordered_word_wick hβ hd hm l time
    have eqH : H=freeHeat (sub_nonneg.mpr time) d m := by
      unfold H
      congr 1
      rw [sharpWords_duration hl]
    dsimp only [g]
    rw [eqH]
    exact ⟨eq.1,((div_eq_iff hz).mp eq.2).trans (mul_comm ..)⟩
  have fs (z : JointOccupation) :
      f z=(readoutScale d r w:ℂ)*((sharpWords w).map (fun l => g l z)).sum := by
    let eval : Op →ₗ[ℂ] ℂ := {
      toFun := fun T => ((H*T) (ket z)).val z
      map_add' := fun A B => by
        simp only [mul_add,LinearMap.add_apply,Submodule.coe_add,lp.coeFn_add,Pi.add_apply]
      map_smul' := fun c T => by
        simp only [Algebra.mul_smul_comm,LinearMap.smul_apply,Submodule.coe_smul,
          lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul] }
    change eval (readoutWord hd m r w)=_
    rw [readout_word_expand,map_smul,map_list_sum,List.map_map]
    rfl
  obtain ⟨s,ts⟩ := sum_summable g (sharpWords w) (fun l hl => (branch l hl).1.of_norm)
  simp only [fs,norm_mul,tsum_mul_left,ts,mul_div_assoc]
  refine ⟨s.norm.mul_left _,?_⟩
  unfold readoutWick
  apply congrArg ((readoutScale d r w:ℂ)*·)
  apply (div_eq_iff hz).mpr
  have term : ∀ l∈sharpWords w, (∑' z,g l z)=
      (phases d l*wickValue β d l.length (l.map Prod.fst))*Z :=
    fun l hl => (branch l hl).2.trans (mul_comm ..)
  rw [List.map_congr_left term]
  induction (sharpWords w) with
  | nil => simp
  | cons l rest ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,ih]

end UV.ThermalPair.PhotonTrace
