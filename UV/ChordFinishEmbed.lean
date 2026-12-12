import UV.ChordFinishColumn
import UV.ChordCauchy
/-! Each normalized mode column is inserted as a rank-one matrix and
its genuine matching diagonal. Bessel bounds the pair simultaneously. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.SectorPlane.WilsonKernel
open scoped ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {m : ℝ}

open scoped ComplexInnerProductSpace
open private norm_sq_tsum from UV.WilsonChargeHSOperator
abbrev Slot := RelativeSpinMode
abbrev Pair := TraceKernel Slot
variable (hd : ChordFrame)
theorem insert_slot (k : Slot) (z : ℓ²(Slot,ℂ)) :
    ∃ y : HSKernel Slot, ‖y‖≤‖z‖ ∧ ∀ p q : Slot, matrixEntry y p q = if q=k then z p else 0 := by
  classical
  let f := fun a : Slot × Slot => if a.2=k then z a.1 else 0
  have row (i : Slot) : HasSum (fun j => ‖f (i,j)‖^2) (‖z i‖^2) := by
    simpa [f,apply_ite] using (hasSum_ite_eq k (‖z i‖^2))
  have sm : Summable (fun p => ‖f p‖^2) := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun i => (row i).summable,by
      simp_rw [fun i => (row i).tsum_eq]
      simpa using (lp.memℓp z).summable (by norm_num)⟩
  let w : HSKernel Slot := ⟨f,memℓp_gen (by simpa using sm)⟩
  refine ⟨w,?_,fun _ _ => rfl⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←norm_sq_tsum]
  change (∑' p, ‖f p‖^2) ≤ _
  rw [sm.tsum_prod]
  simp_rw [fun i => (row i).tsum_eq]
  exact (norm_sq_tsum z).le

theorem embed_exists (i : Fin 4) (k : Slot) (y : Cell hd) :
    ∃ Z : Pair, ‖Z‖≤‖y‖ ∧ Z.1 = matrixEntry Z.2 k k ∧ ∀ p q : Slot,
      matrixEntry Z.2 p q = if q=k then (if p.1=i then ⟪incoming hd p.2,y⟫ else 0) else 0 := by
  obtain ⟨v,hv,eq⟩ := inject_spin (incoming_unit hd) i y
  obtain ⟨w,hw,ew⟩ := insert_slot k v
  refine ⟨(matrixEntry w k k,w),?_,rfl,fun p q => by simp only [ew,eq]⟩
  rw [Prod.norm_def]
  exact max_le ((lp.norm_apply_le_norm (by norm_num) w (k,k)).trans (hw.trans hv)) (hw.trans hv)

def embedFn (i : Fin 4) (k : Slot) (y : Cell hd) := (embed_exists hd i k y).choose

theorem embed_entry (i : Fin 4) (k : Slot) (y : Cell hd) (p q : Slot) :
    matrixEntry (embedFn hd i k y).2 p q =
      if q=k then (if p.1=i then ⟪incoming hd p.2,y⟫ else 0) else 0 :=
  (embed_exists hd i k y).choose_spec.2.2 p q

theorem embed_diag (i : Fin 4) (k : Slot) (y : Cell hd) :
    (embedFn hd i k y).1 = matrixEntry (embedFn hd i k y).2 k k :=
  (embed_exists hd i k y).choose_spec.2.1

theorem pair_ext {X Y : Pair} (e : X.1=Y.1)
    (h : ∀ p q, matrixEntry X.2 p q=matrixEntry Y.2 p q) : X=Y := by
  apply Prod.ext e
  ext p
  exact h p.1 p.2

def embed (i : Fin 4) (k : Slot) : Cell hd →L[ℝ] Pair :=
  LinearMap.mkContinuous {
    toFun := embedFn hd i k
    map_add' := fun y z => by
      apply pair_ext
      · simp only [Prod.fst_add,embed_diag,embed_entry,inner_add_right]; split_ifs <;> simp
      · intro p q
        change _=matrixEntry (embedFn hd i k y).2 p q + matrixEntry (embedFn hd i k z).2 p q
        simp only [embed_entry,inner_add_right]; split_ifs <;> simp
    map_smul' := fun a y => by
      apply pair_ext
      · change _=a • (embedFn hd i k y).1
        simp only [embed_diag,embed_entry,←Complex.coe_smul,inner_smul_right]; split_ifs <;> simp
      · intro p q
        change _=a • matrixEntry (embedFn hd i k y).2 p q
        simp only [embed_entry,←Complex.coe_smul,inner_smul_right]; split_ifs <;> simp }
    1 (fun y => (embed_exists hd i k y).choose_spec.1.trans_eq (one_mul _).symm)

end UV.RelativeSoft.Chord
