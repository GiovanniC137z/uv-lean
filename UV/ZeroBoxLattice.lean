import UV.ZeroBoxChord

/-! Quantized spatial transfer is preserved by every grounded routing. The real geometric-time momentum on the carrier coordinate is never rounded. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

def Grid (d : ℝ) (p : Spatial) := ∀ j : Fin 3,∃ k : ℤ,p j=d*(k:ℝ)

variable {d : ℝ} {p q : Spatial}

theorem grid_zero (d : ℝ) : Grid d 0 := fun _ => ⟨0,by simp⟩

theorem Grid.add (hp : Grid d p) (hq : Grid d q) : Grid d (p+q) := by
  intro j
  obtain ⟨i,hi⟩ := hp j
  obtain ⟨k,hk⟩ := hq j
  exact ⟨i+k,by simp [hi,hk,mul_add]⟩

theorem Grid.neg (hp : Grid d p) : Grid d (-p) := by
  intro j
  obtain ⟨i,hi⟩ := hp j
  exact ⟨-i,by simp [hi]⟩

theorem Grid.unit (hp : Grid d p) {a : ℝ} (ha : a=0 ∨ a=1 ∨ a= -1) :
    Grid d (a • p) := by
  rcases ha with rfl|rfl|rfl
  · rw [zero_smul];exact grid_zero _
  · rw [one_smul];exact hp
  · rw [neg_one_smul];exact hp.neg

theorem grid_sum {ι : Type*} (s : Finset ι) {x : ι → Spatial} (hx : ∀ i,Grid d (x i)) :
    Grid d (∑ i∈s,x i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact grid_zero _
  | insert i s hi ih => rw [Finset.sum_insert hi];exact (hx i).add ih

theorem Grid.gap (hp : Grid d p) (hd : 0<d) (hn : p≠0) : d ≤ ‖p‖ := by
  have he : ∃ j,p j≠0 := by
    by_contra! h
    exact hn (by ext i;exact h i)
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,hk⟩ := hp j
  have hn' : k≠0 := fun he => hj (by rw [hk,he];simp)
  have hi : 1 ≤ |(k:ℝ)| := by
    have ht : (0:ℤ) < |k| := abs_pos.mpr hn'
    exact_mod_cast (show (1:ℤ) ≤ |k| by omega)
  refine le_trans ?_ (PiLp.norm_apply_le p j)
  rw [hk,Real.norm_eq_abs,abs_mul,abs_of_pos hd]
  exact le_mul_of_one_le_right hd.le hi

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

theorem flow_grid {b : Fin n → V} {z : Chart R}
    (hb : ∀ j,Grid d (point (b j))) (hz : ∀ c,Grid d (point (z c))) (i : E) :
    Grid d (point (R.flow b z i)) := by
  by_cases hi : i∈R.tree
  · let e : R.tree := ⟨i,hi⟩
    obtain ⟨U,h⟩ := pivot G R e
    have hx : Grid d (chordMap G R U z) := by
      rw [chord_formula]
      exact grid_sum _ fun c => (hz c).unit (cut_unit G U _)
    have he := conservation G R (e:=e) (U:=U) h b z
    have hh := (grid_sum U hb).add hx.neg
    rw [he,add_neg_cancel_right] at hh
    rcases (cut_unit G U e).resolve_left h.1 with ha|ha
    · rw [ha,one_smul] at hh
      exact hh
    · rw [ha,neg_one_smul] at hh
      simpa only [neg_neg] using hh.neg
  · change Grid d (point (R.flow b z (⟨i,hi⟩ : R.Chord)))
    rw [R.chord_flow]
    exact hz _

end UV.BoxLimit