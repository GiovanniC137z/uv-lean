import UV.ZeroBoxDerivedFreeze
import UV.ZeroBoxCollapse

/-! All locations of every incident photon are produced by the same
labelled mixed variation of the closed component. The reference
word contains no copy of the distinguished label. No Ward inequality
or all-positions hypothesis enters this result. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L)

def kernel (l : Word L) (z : Args L) (x : RootMomentum) : ℂ :=
  (raw H m (lapse z.1) u z.1 z.2 x l).trace

def closed (us : List L) : CTField (Args L) ℂ :=
  collect (kernel H m u) (.mixed us)

def chosen (a : Option (Fin 3)) : Role := match a with
  | none => .temporal
  | some _ => .transverse

def Incident (us : List L) (k : L → Role) :=
  ∀ i,k i≠.free → i∈us ∧ chosen (u i)=k i

def modeAt [DecidableEq L] (s : Aux L) (q : L → V) (i : L) :
    CTField (Args L) ℂ →+ (V → RootMomentum → ℂ) where
  toFun F p x := F (s,Function.update q i p) x
  map_zero' := rfl
  map_add' _ _ := rfl

def traceAt (z : Args L) (x : RootMomentum) : CTField (Args L) ℂ →+ ℂ where
  toFun F := F z x
  map_zero' := rfl
  map_add' _ _ := rfl

def takeTrace : Mat →+ ℂ where
  toFun X := X.trace
  map_zero' := by simp
  map_add' _ _ := by simp

theorem mark_trace {l : Word L} {b} (h : Valid l b) (i : L) (z : Args L) (x : RootMomentum) :
    mark i (kernel H m u) l z x =
      (mark i (raw H m (lapse z.1) u z.1 z.2 x) l).trace := by
  let F := fun k => kernel H m u k z x
  have h1 := mark_map h i (traceAt z x) (kernel H m u) F (fun _ _ => rfl)
  have h2 := mark_map h i takeTrace (raw H m (lapse z.1) u z.1 z.2 x) F (fun _ _ => rfl)
  exact h1.trans h2.symm

variable [DecidableEq L] (s : Aux L) (q : L → V)

theorem atom_placements {l : Word L} {b} (h : Valid l b) {i : L} (hi : i∉b)
    {k : Role} (hk : chosen (u i)=k) :
    Placements H m (lapse s) k (modeAt s q i (mark i (kernel H m u) l)) := by
  have he : modeAt s q i (mark i (kernel H m u) l) =
      fun p x => bill u (lapse s) l * (allSeats H m (lapse s) (paint u s i) p
        (layout u s q l) x).trace := by
    funext p x
    change mark i (kernel H m u) l (s,Function.update q i p) x=_
    rw [mark_trace H m u h,word_seats H m _ u _ _ x i h,Matrix.trace_smul,smul_eq_mul]
    dsimp only
    rw [Function.update_self,fixed_layout u s q p (show i∉l.sum from h.mass.symm ▸ hi)]
  rw [he]
  by_cases hz : bill u (lapse s) l=0
  · simp only [hz,zero_mul];exact .zero
  obtain ⟨w,hw⟩ := cycle_exists u s q h hz
  rw [hw]
  have hr : (paint u s i).role=k := by
    rw [←hk]
    cases hi' : u i <;> simp [paint,hi',Mark.role,chosen]
  exact .scale (fun _ => bill u (lapse s) l) (.atom w _ hr)

theorem assembled {us : List L} {k : L → Role} (hn : us.Nodup) (h : Incident u us k) :
    Assembled H m lapse k (closed H m u us) := by
  intro i hi s q
  obtain ⟨hu,hk⟩ := h i hi
  obtain ⟨w,hw⟩ := front hu
  have ho : i∉(w:Multiset L) := (List.nodup_cons.mp (hw.nodup_iff.mp hn)).1
  change Placements H m (lapse s) (k i) (modeAt s q i (collect (kernel H m u) (.mixed us)))
  rw [collect_mixed hw,CTVariation.mixed,collect_diff]
  let P := fun f => Placements H m (lapse s) (k i) (modeAt s q i f)
  refine (uses_mixed w).lift P (fun hp hq => Placements.add hp hq) ?_ (mark i (kernel H m u)) ?_
  · intro f hf
    have hz := Placements.scale (fun _ => (-1:ℂ)) hf
    dsimp only [P]
    rw [map_neg]
    simp only [neg_one_mul] at hz
    exact hz
  intro l hl
  exact atom_placements H m u s q hl ho hk

end UV.BoxLimit.Source
