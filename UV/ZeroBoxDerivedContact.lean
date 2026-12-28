import UV.ZeroBoxDerivedJacobi
import UV.ZeroBoxDerivedRoute
import UV.ZeroBoxMatch
import UV.ZeroBoxPlace

/-! A single frozen Wilson contact in three equivalent forms. Its
directions are unit spatial vectors. Permutation of the marks within
the contact follows from the symmetry of mixed source derivatives. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff Matrix.Norms.L2Operator SchwartzMap
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

abbrev Kind (L : Type) := L → Option (Fin 3)
def dir (u : Kind L) (i : L) := axis ((u i).getD 0)
def dirs (u : Kind L) (l : List L) (j : Fin l.length) := dir u (l.get j)
def vec (u : Kind L) (i : L) := (dir u i).val

variable (f : 𝓢(Spatial,Mat)) (u : Kind L)

theorem directions_cons (i : L) (l : List L) :
    dirs u (i::l)=Fin.cons (dir u i) (dirs u l) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [dirs]
  | succ j => simp [dirs]

theorem list_jet (l : List L) (y : Spatial) :
    ctJet (l.map (vec u)) f y=jet f (dirs u l) y := by
  induction l generalizing y with
  | nil => simp [jet,ctJet]
  | cons i l ih =>
    rw [List.map_cons,ctJet,directions_cons]
    simp_rw [ih]
    simpa only [zero_smul,add_zero,vec] using (jet_step f (dirs u l) (dir u i) y 0).deriv

def symbol (a : Multiset L) (y : Spatial) := moment f y (vec u) a

theorem symbol_eq (a : Multiset L) (y : Spatial) :
    symbol f u a y=jet f (dirs u a.toList) y := list_jet f u _ _

theorem smooth_symbol (a : Multiset L) : ContDiff ℝ ∞ (symbol f u a) :=
  ctJet_smooth (f.smooth _) _

theorem symbol_cons (a : Multiset L) (i : L) (y : Spatial) :
    symbol f u (i ::ₘ a) y=fderiv ℝ (symbol f u a) y (vec u i) :=
  moment_add_mark (f.smooth _) y (vec u) i a

def frozen (a : Multiset L) (p : Spatial) : RootWilsonRoute Unit :=
  ⟨a.toList.length,dirs u a.toList,fun _ => p,fun _ _ => 0,measurable_const,
    fun _ => measurable_const⟩

theorem frozen_value (a : Multiset L) (p y : Spatial) :
    (frozen u a p).value f () y=symbol f u a (y+p) := by
  rw [symbol_eq]
  simp [frozen,RootWilsonRoute.value,gradedWilsonMark,jet]

theorem fresh_value (a : Multiset L) (i : L) (p y : Spatial) :
    (more (frozen u a p) (dir u i)).value f () y=symbol f u (i ::ₘ a) (y+p) := by
  have hx := along_wilson (frozen u a p) f () (dir u i) y 0
  rw [zero_smul,add_zero] at hx
  have hd : HasDerivAt (fun t : ℝ => symbol f u a (y+p+t • vec u i))
      (symbol f u (i ::ₘ a) (y+p)) 0 := by
    rw [symbol_cons]
    have h : HasDerivAt (fun t : ℝ => y+p+t • vec u i) (vec u i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (vec u i)).const_add (y+p)
    simpa only [Function.comp_def,zero_smul,add_zero] using
      (((smooth_symbol f u a).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [frozen_value,add_right_comm y _ p] at hx
  exact hx.unique hd

theorem single_symbol (i : L) (y : Spatial) :
    symbol f u {i} y=fderiv ℝ f y (vec u i) := by
  change symbol f u (i ::ₘ 0) y=_
  rw [symbol_cons]
  have he : symbol f u 0=f := by
    funext x
    simp [symbol,moment,ctJet]
  rw [he]

end UV.BoxLimit.Source
