import UV.CTPreparedTorus

/-! Each internal occurrence belongs to exactly one open or closed
component. External marks are retained, including repeated directions. -/
noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.CTSew

variable {P E C O : Type*}
abbrev Mark (P E : Type*) := Option (E × Bool) × P

def factor (f : E × Bool → ℝ) (u : Mark P E) := u.1.elim 1 f

def allEnds [Fintype E] [Fintype C] [Fintype O] (x : C → List (Mark P E)) (y : O → List (Mark P E)) :=
  ((univ.toList.flatMap fun i => (x i).filterMap Prod.fst) ++
   (univ.toList.flatMap fun i => (y i).filterMap Prod.fst)).Perm
    (univ : Finset (E × Bool)).toList

def scale (f : E × Bool → ℝ) (l : List (Mark P E)) := (l.map (factor f)).prod

private theorem family [Fintype C] (x : C → List (Mark P E)) (f : E × Bool → ℝ) :
    (∏ i,scale f (x i)) =
      ((univ.toList.flatMap fun i => (x i).filterMap Prod.fst).map f).prod := by
  have h (l : List (Mark P E)) : scale f l=((l.filterMap Prod.fst).map f).prod := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [scale,List.map_cons,List.prod_cons,←scale,ih]
      rcases a with ⟨_|i,v⟩ <;> simp [factor]
  rw [← Finset.prod_map_toList]
  generalize (univ : Finset C).toList=l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.prod_cons,h (x i),List.flatMap_cons,List.map_append,List.prod_append,ih]

theorem end_product [Fintype E] [Fintype C] [Fintype O] {x : C → List (Mark P E)}
    {y : O → List (Mark P E)} (h : allEnds x y) (f : E × Bool → ℝ) :
    (∏ i,scale f (x i)) * (∏ i,scale f (y i))=∏ i,f i := by
  rw [family,family,←List.prod_append,←List.map_append,(List.Perm.map f h).prod_eq,Finset.prod_map_toList]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
def direction (f : E × Bool → ℝ) (u : Mark P E) := factor f u • u.2

theorem jet {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (g : P → D) (l : List (Mark P E)) (f : E × Bool → ℝ) (x : P) :
    ctJet (l.map (direction f)) g x = scale f l • ctJet (l.map Prod.snd) g x := by
  unfold scale
  induction l generalizing x with
  | nil => simp [ctJet]
  | cons u l ih =>
    let k := fun t : ℝ => ctJet (l.map Prod.snd) g (x+t • u.2)
    have h : deriv (fun t : ℝ => ctJet (l.map Prod.snd) g (x+t • (factor f u • u.2))) 0 =
        factor f u • deriv k 0 := by
      simpa only [k,zero_mul,smul_smul,mul_comm] using deriv_comp_mul_left (factor f u) k 0
    simp only [List.map_cons,List.prod_cons,ctJet,ih,← Pi.smul_def,deriv_const_smul',direction]
    rw [h,smul_smul,mul_comm]

end UV.SectorPlane.CTSew
