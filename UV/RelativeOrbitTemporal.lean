import UV.RelativeOrbitSeries

/-! All-temporal contacts in the same translated orbit. -/
noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} (q : ι → P)

theorem walk_append (F : ι → P → B) (l b : List ι) (x : P) :
    walk q F (l++b) x = walk q F l x * walk q F b (x + shift q l) := by
  induction l generalizing x with
  | nil => simp [walk,shift]
  | cons i l ih => simp [walk,ih,shift,add_assoc,mul_assoc]

theorem chronological (D : P → B) (l : List ι) (x : P) :
    walk q (fun _ y => D y) l x =
      twoBandOrderedProduct (fun j => D (x+shift q (l.take j))) l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [walk_append,ih,List.length_append,List.length_singleton,twoBandOrderedProduct]
    simp only [walk,mul_one,List.take_left]
    congr 1
    suffices ∀ n ≤ l.length, twoBandOrderedProduct (fun j => D (x+shift q (l.take j))) n =
        twoBandOrderedProduct (fun j => D (x+shift q ((l++[i]).take j))) n from this _ le_rfl
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih' =>
      intro h
      rw [twoBandOrderedProduct,twoBandOrderedProduct,ih' (by omega),
        List.take_append_of_le_length (by omega : n ≤ l.length)]

def word (F G : ι → P → B) (m g σ : ℝ) (l : List ι) (x : P) :=
  (walk q (insert F m g σ) l x).trace - (walk q (insert G m 0 σ) l x).trace

theorem walk_congr {F G : ι → P → B} (l : List ι)
    (h : ∀ i ∈ l, ∀ x, F i x = G i x) (x : P) : walk q F l x = walk q G l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [walk,walk,h i (by simp),ih (fun j hj => h j (by simp [hj]))]

theorem temporal_word {F G : ι → P → B} (m g σ : ℝ) (l : List ι)
    (h : ∀ i ∈ l, ∀ x, F i x = 1 ∧ G i x = 1) :
    word q F G m g σ l = twoBandRelativeWord m g σ l.length
      (fun j => (shift q (l.take j)).1) (fun j => (shift q (l.take j)).2) := by
  funext x
  unfold word
  rw [walk_congr q (G:=fun _ => R m g σ) l (fun i hi x => by simp [insert,(h i hi x).1]),
    walk_congr q (F:=insert G m 0 σ) (G:=fun _ => R m 0 σ) l (fun i hi x => by simp [insert,(h i hi x).2]),
    chronological,chronological]
  simp [R,twoBandRelativeWord,twoBandSpatialHop]

theorem kill (F : ι → P → B) (l : List ι) {i : ι} (hi : i ∈ l)
    (h : ∀ x, F i x = 0) (x : P) : walk q F l x = 0 := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    rw [walk]
    rcases List.mem_cons.mp hi with e|e
    · rw [←e,h,zero_mul]
    · rw [ih e,mul_zero]

def cost (F : ι → Spatial → B) : List ι → Spatial → ℝ
  | [],_ => 1
  | i::l,k => ‖F i k‖ * cost F l (k+(q i).2)

theorem cost_nonneg (F : ι → Spatial → B) (l : List ι) (k : Spatial) :
    0 ≤ cost q F l k := by
  induction l generalizing k with
  | nil => exact zero_le_one
  | cons i l ih => exact mul_nonneg (norm_nonneg _) (ih _)

theorem cost_sup {F : ι → Spatial → B} {C : ℝ} (hC : 0≤C) (hf : ∀ i k, ‖F i k‖ ≤ C)
    (l : List ι) (k : Spatial) : cost q F l k ≤ C^l.length := by
  induction l generalizing k with
  | nil => simp [cost]
  | cons i l ih =>
    rw [cost,List.length_cons,pow_succ']
    exact mul_le_mul (hf _ _) (ih _) (cost_nonneg _ _ _ _) hC

scoped instance : MeasurableSpace B := borel _
scoped instance : BorelSpace B := ⟨rfl⟩

theorem cost_measurable {F : ι → Spatial → B} (h : ∀ i, Measurable (F i)) (l : List ι) :
    Measurable (cost q F l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih => exact (h i).norm.mul (ih.comp (measurable_id.add_const (q i).2))

end UV.SectorPlane.RelativeOrbit
