import UV.ZeroBoxDerivedSeries
import UV.ZeroBoxDerivedIntegral

/-! A concrete Fourier action with a single source variable per label.
All subsets contribute to the same entry when their transfers agree.
The temporal primitive has been factored out, leaving −1 on each
singleton temporal vertex. The spatial part is the straight Wilson
multiplier, with the column momentum as its base. -/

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
variable (H : RootedHopping ι) (u : Kind L) (q : L → V)

def momentum (a : Multiset L) := orderedPhotonChart (flux q a)
def chord (j : RootMomentum) (a : Multiset L) : RootWilsonRoute Unit :=
  ⟨a.toList.length,dirs u a.toList,fun _ => j.2,fun k _ => point (q (coord a k)),
   measurable_const,fun _ => measurable_const⟩

def incoming (i : RootMomentum) (a : Multiset L) := i-momentum q a

def onContact (i j : RootMomentum) (a : Multiset L) (_ : RootMomentum) : Mat :=
  if incoming q i a=j then
    if spatial u a then 0 else if a.card=1 then (-1:ℂ) • (1:Mat) else 0
  else 0

def hopContact (i j : RootMomentum) (a : Multiset L) (x : RootMomentum) : Mat :=
  if incoming q i a=j then
    if spatial u a then ctRoot H (chord u q j a) () x else 0
  else 0

variable [Fintype L] [DecidableEq L]

def targets (i : RootMomentum) : Finset RootMomentum :=
  Finset.univ.image (fun A : Finset L => incoming q i A.val)

def action : CTAction H Unit (L → ℝ) RootMomentum where
  shift i _ := i
  measurable _ := measurable_const
  V i j _ x := series (fun a => onContact (ι:=ι) u q i j a x)
  W i j _ x := series (fun a => hopContact H u q i j a x)
  temporal := by
    intro i j
    apply series_contacts (onContact (ι:=ι) u q i j)
    intro a
    by_cases hi : incoming q i a=j
    · by_cases ha : spatial u a
      · left;simp [onContact,hi,ha]
      by_cases ht : a.card=1
      · right;exact ⟨(),-1,fun x => by simp [onContact,hi,ha,ht,ctTemporal,ctVertex]⟩
      left;simp [onContact,hi,ha,ht]
    left;simp [onContact,hi]
  spatial := by
    intro i j
    apply series_contacts (hopContact H u q i j)
    intro a
    by_cases hi : incoming q i a=j
    · by_cases ha : spatial u a
      · right;exact ⟨chord u q j a,1,fun x => by simp [hopContact,hi,ha]⟩
      left;simp [hopContact,hi,ha]
    left;simp [hopContact,hi]
  steps := targets q
  support := by
    intro i j hj _ x y
    have hh (A : Finset L) : incoming q i A.val≠j :=
      fun h => hj (Finset.mem_image.mpr ⟨A,Finset.mem_univ _,h⟩)
    simp only [series,onContact,hopContact,hh,if_false,smul_zero,Finset.sum_const_zero,and_self]

end UV.BoxLimit.Source
