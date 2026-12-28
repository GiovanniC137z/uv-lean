import UV.ZeroKuboVacStrip

/-! The change to ordered carrier durations and reduced spatial displacements is triangular and preserves the joint product measure. The basepoint is fixed in this step. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def reduce (R : ℝ) (z : Step) : Step :=
  (z.1,twoBandCellReduce (side R) (side R) (side R) z.2)

theorem reduce_measurable (R : ℝ) : Measurable (reduce R) :=
  measurable_fst.prodMk ((twoBand_cell_reduce_measurable ..).comp measurable_snd)

theorem shift_preserve (hr : 0<R) (z : Step) :
    MeasurePreserving (fun y => reduce R (y-z)) (full R) (full R) :=
  (measurePreserving_sub_right (volume : Measure ℝ) z.1).prod
    (twoBand_cell_origin_preserving (side_pos hr) (side_pos hr) (side_pos hr) z.2)

def rootJoin (z : Step) (v : Walk n) : Walk (n+1) := Fin.cons z v
def raw (z : Step) (v : Walk n) : Walk n :=
  fun i => v i - rootJoin z v i.castSucc
def short (R : ℝ) (z : Step) (v : Walk n) : Walk n :=
  fun i => reduce R (raw z v i)

theorem raw_cons (z y : Step) (v : Walk n) :
    raw z (rootJoin y v)=rootJoin (y-z) (raw y v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [raw,rootJoin]

theorem short_cons (R : ℝ) (z y : Step) (v : Walk n) :
    short R z (rootJoin y v)=rootJoin (reduce R (y-z)) (short R y v) := by
  unfold short
  rw [raw_cons]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [rootJoin]

theorem join_cont (n : ℕ) :
    Continuous (Function.uncurry (rootJoin (n:=n))) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  exact (continuous_apply j).comp continuous_snd

theorem short_meas (R : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (short R (n:=n))) := by
  apply measurable_pi_lambda
  intro i
  exact (reduce_measurable R).comp
    (((measurable_pi_apply i).comp measurable_snd).sub
      ((measurable_pi_apply i.castSucc).comp (join_cont n).measurable))

def split (n : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Step) 0

theorem split_join (z : Step) (v : Walk n) : (split n).symm (z,v) = rootJoin z v := by
  simp [split,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,rootJoin]

theorem split_law (μ : Measure Step) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (split n) (traceLaw μ (n+1)) (μ.prod (traceLaw μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0

theorem short_law (hr : 0<R) (n : ℕ) (z : Step) :
    MeasurePreserving (short R (n:=n) z) (traceLaw (full R) n) (traceLaw (full R) n) := by
  induction n generalizing z with
  | zero =>
    have he : short R (n:=0) z = id := funext fun _ => Subsingleton.elim _ _
    rw [he];exact MeasurePreserving.id _
  | succ n ih =>
    letI : SigmaFinite (traceLaw (full R) n) := by unfold traceLaw;infer_instance
    have hs := split_law (full R) n
    have hp := (shift_preserve hr z).skew_product (short_meas R n)
      (ae_of_all _ fun y => (ih y).map_eq)
    have hh := hs.symm.comp (hp.comp hs)
    convert hh using 1
    funext v
    obtain ⟨⟨y,o⟩,rfl⟩ := (split n).symm.surjective v
    simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply]
    simp only [split_join,short_cons]

end UV.SlabPhoton.Vacuum
