import UV.CTPacketHard

/-! Every tree current has a grounded cut formula with coefficients in {−1,0,1}. It applies to parallel edges, loops and unmarked vertices without any additional condition on the chosen tree. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

open private cutSign from UV.CTPacketHard

def point (q : V) : Spatial := (orderedPhotonChart q).2

def S (G : CTPacketGraph E n) (U : Finset (Fin n)) (i : E) :=
  cutSign U (G.dst i) - cutSign U (G.src i)

omit [Fintype E] [DecidableEq E] in
theorem cut_unit (U : Finset (Fin n)) (i : E) :
    S G U i = 0 ∨ S G U i = 1 ∨ S G U i = -1 := by
  unfold S
  cases G.dst i <;> cases G.src i <;> simp only [cutSign] <;> (try split_ifs) <;> norm_num

omit [Fintype E] [DecidableEq E] in
theorem cut_cross (U : Finset (Fin n)) (i : E) :
    S G U i ≠ 0 ↔ ctCrosses U (G.src i) (G.dst i) := by
  unfold S ctCrosses
  cases G.dst i <;> cases G.src i <;> simp [cutSign,ctSide] <;> (try split_ifs) <;> simp_all

omit [Fintype E] in
theorem pivot (e : R.tree) :
    ∃ U : Finset (Fin n), S G U e ≠ 0 ∧ ∀ i ∈ R.tree,i ≠ e.val → S G U i=0 := by
  classical
  let t := fun v => R.basis.coord e (ctVertexAxis v)
  have h (i : R.tree) :
      t (G.dst i) - t (G.src i) = if e=i then 1 else 0 := by
    dsimp only [t]
    rw [←map_sub,←G.row,←R.edge_eq]
    simp [Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have ht : t (G.dst e) ≠ t (G.src e) := by
    have he := h e
    rw [if_pos rfl] at he
    exact sub_ne_zero.mp (by rw [he];norm_num)
  have ex : ∃ a : ℝ,a≠0 ∧ ¬(t (G.src e)=a ↔ t (G.dst e)=a) := by
    by_cases he : t (G.src e)=0
    · exact ⟨t (G.dst e),by rwa [←he],fun u => ht (u.mpr rfl).symm⟩
    · exact ⟨_,he,fun u => ht (u.mp rfl)⟩
  obtain ⟨a,ha,hne⟩ := ex
  let U := Finset.univ.filter (fun i : Fin n => t (some i)=a)
  have hu (v) : ctSide U v ↔ t v=a := by
    cases v with
    | none => simp [ctSide,t,ha.symm]
    | some i => simp [ctSide,U]
  refine ⟨U,(cut_cross G U e).mpr (by unfold ctCrosses;simpa only [hu] using hne),?_⟩
  intro i hi hne'
  by_contra hz
  have hc := (cut_cross G U i).mp hz
  have ht' : t (G.dst i)=t (G.src i) :=
    sub_eq_zero.mp ((h ⟨i,hi⟩).trans (if_neg (fun he => hne' (congrArg Subtype.val he.symm))))
  exact hc (by rw [hu,hu,ht'])

end UV.BoxLimit