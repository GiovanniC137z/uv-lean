import UV.PairDiracRepairInsertions

/-! Produce the summable hopping vertex and the bounded kinetic vertex for all contact orders. No summability or order estimate on the vertices is an input. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {n m : ℕ} {T a : ℝ} (M : Model)
    (b : Route X)

theorem off_certificate (ht : 0≤T) (ha : 0<a) (l : Chord X n) :
    ∃ (v : Vertex X T) (B : ℝ),v.val = offVertex M a b l ∧ 0≤B ∧
      SummedSite v (fun x => B*bill a l x) := by
  obtain ⟨C,hC,hf⟩ := factor_uniform ha ht
  obtain ⟨D,hD,hg⟩ := hop_sum M.hd M.ht M.g n
  let v : Vertex X T :=
    { val := offVertex M a b l
      mass := fun x j => C^n * bill a l x * ‖paired M b l x j‖
      nonneg := fun x j => mul_nonneg (mul_nonneg (by positivity)
        (bill_pos _ _ _).le) (norm_nonneg _)
      bound := by
        intro x j t h
        rw [offVertex,norm_smul,alpha_norm]
        exact mul_le_mul_of_nonneg_right
          ((le_mul_of_one_le_left (norm_nonneg _) (size_one l x)).trans
            (phase_cost hf l x h)) (norm_nonneg _)
      meas := off_meas M a b l }
  refine ⟨v,C^n*D,rfl,by positivity,fun x => ?_⟩
  obtain ⟨hs,hu⟩ := hg (axis l x) (b.offset x+shift l x)
  change Summable (fun j => C^n*bill a l x*‖paired M b l x j‖) ∧
    (∑' j,C^n*bill a l x*‖paired M b l x j‖) ≤ C^n*D*bill a l x
  refine ⟨hs.mul_left _,?_⟩
  rw [tsum_mul_left,mul_right_comm (C^n) D]
  exact mul_le_mul_of_nonneg_left hu (mul_nonneg (by positivity) (bill_pos _ _ _).le)

theorem square_cost (n m : ℕ) (hn : 0<n+m) :
    ∃ B : ℝ, 0<B ∧ ∀ (l : Chord X n) (d : Chord X m) (x : X) (j : Site),
      ‖squareSpin M b l d x j‖ ≤ B*size l x*size d x := by
  obtain ⟨B,hB,h⟩ := kinetic_contact M.hm M.ht n m hn
  refine ⟨B*2,by positivity,fun l d x j => ?_⟩
  simp only [squareSpin,norm_smul,beta_norm,mul_one,Complex.norm_real,norm_mul]
  have he := h (axis l x) (axis d x) (b.offset x+shift l x)
    (b.offset x+transfer l x+shift d x) (orderedTorusMomentum M.δ j)
  apply he.trans
  exact (mul_le_mul_of_nonneg_left (link_distance l d x (b.offset x)) hB.le).trans_eq
    (by ring)

theorem on_certificate (ht : 0≤T) (ha : 0<a) (l : Chord X n) (d : Chord X m)
    (hn : 0<n+m) :
    ∃ (v : Vertex X T) (B : ℝ),v.val = onVertex M a b l d ∧ 0≤B ∧
      BoundedSite v (fun x => B*(bill a l x*bill a d x)) := by
  obtain ⟨C,hC,hf⟩ := factor_uniform ha ht
  obtain ⟨B,hB,h⟩ := square_cost M b n m hn
  let R := B*C^n*C^m
  have hr : 0≤R := by unfold R; positivity
  refine ⟨⟨onVertex M a b l d,fun x _ => R*(bill a l x*bill a d x),fun x _ =>
    mul_nonneg hr (mul_nonneg (bill_pos _ _ _).le (bill_pos _ _ _).le),?_,
    on_meas M a b l d⟩,R,rfl,hr,fun _ _ => le_rfl⟩
  intro x j t he
  rw [onVertex,norm_smul,norm_mul]
  have hl := zero_le_one.trans (size_one l x)
  have hd := zero_le_one.trans (size_one d x)
  calc
    _ ≤ ‖phases a l x t‖ * ‖phases a d x t‖ * (B*size l x*size d x) :=
      mul_le_mul_of_nonneg_left (h l d x j) (by positivity)
    _ = B*((size l x*‖phases a l x t‖)*(size d x*‖phases a d x t‖)) := by ring
    _ ≤ B*((C^n*bill a l x)*(C^m*bill a d x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (phase_cost hf l x he) (phase_cost hf d x he)
        (by positivity) (mul_nonneg (by positivity) (bill_pos _ _ _).le)) hB.le
    _ = _ := by unfold R; ring

end UV.FixedShell
