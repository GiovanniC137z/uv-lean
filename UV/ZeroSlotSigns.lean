import UV.ZeroSlotPull

/-! Ward subtraction in the opposite leg promotes single and repeated differences to estimates uniform after division by both soft powers. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Topology Matrix.Norms.L2Operator
namespace UV.DoubleSoft

set_option maxHeartbeats 1400000

theorem insert_left (x y a : K) : (![x,y] : Q 2)+Pi.single 0 a = ![x+a,y] := by
  funext i
  fin_cases i <;> simp [Pi.single_apply]

theorem insert_right (x y a : K) : (![x,y] : Q 2)+Pi.single 1 a = ![x,y+a] := by
  funext i
  fin_cases i <;> simp [Pi.single_apply]

theorem two_sided {F : Q 2 → ℂ} {A : ℝ} (h : Osc 3 A F)
    (hl : ∀ y,F ![0,y]=0) (hr : ∀ x,F ![x,0]=0) :
    Two A (fun x y => F ![x,y]) := by
  refine ⟨h.nn,hl,hr,?_,?_,?_,?_⟩
  · intro x u y
    have he := ((h.2 0 u).2 1 y).bound ![x,0]
    simpa only [vary,insert_left,insert_right,zero_add,hr,sub_zero] using he
  · intro x y v
    have he := ((h.2 1 v).2 0 x).bound ![0,y]
    simpa only [vary,insert_left,insert_right,zero_add,hl,sub_zero] using he
  · intro x u y
    have he := (((h.2 0 u).2 0 x).2 1 y).bound ![0,0]
    simpa only [vary,insert_left,insert_right,zero_add,hr,hl,sub_zero,
      mul_right_comm A ‖u‖ ‖x‖] using he
  · intro x y v
    have he := (((h.2 1 v).2 1 y).2 0 x).bound ![0,0]
    simpa only [vary,insert_left,insert_right,zero_add,hr,hl,sub_zero,
      mul_right_comm A ‖v‖ ‖y‖] using he

open UV.HeatLinkMarks.HeatSewing

variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V] (G : HeatSewing h t V (Fin 2))
variable {a m : ℝ}

theorem raw_limit (ha : 0<a) (hm : 0<m) (U : Tests h t (Fin 2)) (q : Flow h t)
    (u : UnitVector K) :
    ∃ z : ℂ, ∀ (k : ℕ → K), Tendsto k atTop (𝓝 0) →
      (∀ n,k n≠0) → Tendsto (fun n => ‖k n‖⁻¹ • k n) atTop (𝓝 u.val) →
      Tendsto (fun n => raw G a m U q ![k n,-k n]/(‖k n‖:ℂ)^2) atTop (𝓝 z) := by
  obtain ⟨_,h⟩ := raw_variation G ha hm U q 3
  exact (two_sided h (fun y => raw_zero G ha hm U q ![0,y] 0 rfl)
    (fun x => raw_zero G ha hm U q ![x,0] 1 rfl)).limit u

end UV.DoubleSoft