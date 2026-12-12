import UV.RelativeOrbit
import Mathlib.Analysis.SpecificLimits.Normed

/-! Finite sections with a negligible boundary, valid even when the
transfer group is dense. Count each distinct momentum exactly once. -/
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} [Fintype ι] (q : ι → P)
open scoped Classical in
def box (n : ℕ) : Finset P :=
  (Fintype.piFinset (fun _ : ι => range (n+1))).image fun w => ∑ i, w i • q i

theorem box_pos (n : ℕ) : 0 < (box q n).card := by
  apply card_pos.mpr
  exact ⟨_,mem_image.mpr ⟨fun _ => 0,Fintype.mem_piFinset.mpr (by simp),rfl⟩⟩

theorem box_card (n : ℕ) : (box q n).card ≤ (n+1)^Fintype.card ι := by
  classical
  unfold box
  apply card_image_le.trans
  simp [Fintype.card_piFinset]

theorem box_mono : Monotone (box q) := by
  intro m n h x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨w,Fintype.mem_piFinset.mpr fun i =>
    range_mono (Nat.succ_le_succ h) (Fintype.mem_piFinset.mp hw i),rfl⟩

theorem box_add {n : ℕ} {a : P} (ha : a ∈ box q n) (j : ι) : a+q j ∈ box q (n+1) := by
  classical
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨fun i => w i + if j=i then 1 else 0,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    have h := mem_range.mp (Fintype.mem_piFinset.mp hw i)
    rw [mem_range]
    split <;> omega
  · simp [add_smul,sum_add_distrib,ite_smul]

theorem box_stays {n r : ℕ} {a : P} (ha : a ∈ box q n)
    (l : List ι) (hl : n+l.length ≤ r) : stays q (box q r) l a := by
  induction l generalizing n a with
  | nil => trivial
  | cons i l ih =>
    simp only [List.length_cons] at hl
    have h := box_add q ha i
    exact ⟨box_mono q (by omega : n+1 ≤ r) h,ih h (by omega)⟩

theorem slow_step (r : ℕ) {z : ℝ} (hz : 1<z) :
    ∃ n, ((box q (n+r)).card:ℝ) ≤ z * (box q n).card := by
  by_contra! h
  have hz' : 0 < z := by linarith
  have hh (k : ℕ) : z^k ≤ ((box q (k*r)).card:ℝ) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact_mod_cast box_pos q (0*r)
    | succ k ih =>
      rw [pow_succ',Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_left ih hz'.le).trans (h _).le
  let d := Fintype.card ι
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d hz).mul_const (((r:ℝ)+1)^d)
  rw [zero_mul] at ht
  obtain ⟨k,hk,h1⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  apply (not_le_of_gt hk)
  rw [div_mul_eq_mul_div,←mul_pow,le_div_iff₀ (by positivity),one_mul]
  refine (hh k).trans ?_
  have hc := box_card q (k*r)
  have hkr : k*r+1 ≤ k*(r+1) := by rw [Nat.mul_succ]; omega
  exact_mod_cast hc.trans (Nat.pow_le_pow_left hkr d)

open scoped Classical in
def hits (S : Finset P) (l : List ι) := (univ.filter (fun a : S => stays q S l a)).card

theorem hits_bounds (n r : ℕ) (l : List ι) (hl : l.length ≤ r) :
    (box q n).card ≤ hits q (box q (n+r)) l ∧ hits q (box q (n+r)) l ≤ (box q (n+r)).card := by
  classical
  unfold hits
  constructor
  · let f : ↥(box q n) → ↥(box q (n+r)) := fun a => ⟨a,box_mono q (Nat.le_add_right _ _) a.property⟩
    have hi : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : ↥(box q (n+r)) => z.val) h)
    have hh : univ.image f ⊆ univ.filter (fun a => stays q (box q (n+r)) l a) := by
      intro b hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨mem_univ _,box_stays q a.property l (by omega)⟩
    simpa [card_image_of_injective _ hi] using card_le_card hh
  · simpa using (card_filter_le (s:=univ) (fun a : ↥(box q (n+r)) => stays q (box q (n+r)) l a))
end UV.SectorPlane.RelativeOrbit
