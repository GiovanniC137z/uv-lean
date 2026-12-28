import UV.ZeroBoxDerivedTrace

/-! The based logarithm can be computed entirely with modes in the
given spatial box. Every Fourier successor of a grid state is on
the same grid, so a finite restriction realizing the mixed jet exists
already inside that grid. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (q : L → V)
  {d : ℝ} (hq : ∀ i,Grid d (point (q i)))

include hq

omit [DecidableEq L] in
theorem targets_grid {k : RootMomentum} (hk : Grid d k.2)
    {j : RootMomentum} (hj : j∈targets q k) : Grid d j.2 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
  unfold incoming
  rw [sub_eq_add_neg]
  exact hk.add (total_grid q hq a.val).neg

omit [DecidableEq L] in
theorem all_grid (p : CTVariation (L → ℝ)) {k : RootMomentum} (hk : Grid d k.2) :
    let U := (action H u q).source m (r:=fun _ => 0) measurable_const (by simp)
    ∀ j∈U.needed p k, Grid d j.2 := by
  intro U
  induction p generalizing k with
  | root vs =>
    intro j hj
    have hh : j=k := Finset.mem_singleton.mp hj
    exact hh.symm ▸ hk
  | add a b ha hb =>
    intro j hj
    rw [CTShift.needed] at hj
    rcases Finset.mem_union.mp hj with h | h
    · exact ha hk j h
    exact hb hk j h
  | neg a ha => exact ha hk
  | insert v vs b ih =>
    intro j hj
    rw [CTShift.needed] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hk
    rcases Finset.mem_union.mp hj with hj | hj
    · exact targets_grid q hq hk hj
    obtain ⟨l,hl,hj⟩ := Finset.mem_biUnion.mp hj
    exact ih (k:=l) (targets_grid q hq hk hl) j hj

theorem grid_logarithm (us : List L) (hm : 0<m) (h0 : momentum q us=0)
    (x : RootMomentum) (hx : Grid d x.2) :
    let A := action H u q
    ∃ (S : Finset RootMomentum) (hs : (0:RootMomentum)∈S),
      (∀ j∈S,Grid d (x+j).2) ∧
      (∀ᶠ y in 𝓝 (0:L → ℝ), Complex.exp (∑ k,A.basedLog m S () x k y) =
        (A.base m S () x y+A.spatialPart S () x y).det/(A.base m S () x y).det) ∧
      ctJet (us.map pulse) (A.basedLog m S () x ⟨0,hs⟩) 0=density H m u us q x := by
  intro A
  let p := CTVariation.mixed (us.map pulse)
  let S := A.reach m (us.map pulse) 0
  have hs : 0∈S :=
    (A.source m (r:=fun _ => 0) measurable_const (by simp)).mem_needed p 0
  refine ⟨S,hs,?_,A.normalized hm S () x,log_jet H m u q x hm h0 S hs (Finset.Subset.refl _)⟩
  intro j hj
  exact hx.add (all_grid H m u q hq p (k:=0) (grid_zero _) j hj)

end UV.BoxLimit.Source
