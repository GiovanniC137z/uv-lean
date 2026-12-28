import UV.ZeroBoxRoute

/-! Fraction coordinates for a straight Wilson segment. The bounded extension of a fraction agrees with the coordinate on the entire closed cube. Repeated labels are counted with their full multiplicity. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
local notation "Args" => S × (L → V)

def fraction (t : ℝ) := min 1 (max 0 t)

theorem fraction_bound (t : ℝ) : ‖fraction t‖ ≤ 1 := by
  rw [fraction,Real.norm_of_nonneg (by positivity)]
  exact min_le_left _ _

theorem fraction_ae (k : ℕ) : ∀ᵐ t ∂twoBandPathFractions k,∀ i,fraction (t i)=t i := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  apply ae_all_iff.mpr
  intro i
  have hm : ∀ᵐ y ∂μ,y∈Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [(measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae hm]
    with t ht
  rw [fraction,max_eq_right ht.1,min_eq_right ht.2]

variable (p : PathData S L) {k : ℕ} (l : Fin k → L)

def markedPath (p : PathData S L) (l : Fin k → L) : PathData (S × (Fin k → ℝ)) L where
  offset x := p.offset x.1
  h := p.h.comp measurable_fst
  ratio i x := p.ratio i x.1+∑ j : Fin k,if i=l j then fraction (x.2 j) else 0
  meas i := by
    apply (p.meas i |>.comp measurable_fst).add
    apply Finset.measurable_sum
    intro j _
    by_cases h : i=l j
    · simp only [if_pos h]
      unfold fraction
      fun_prop
    simp only [if_neg h]
    exact measurable_const
  bound i := by
    obtain ⟨C,hC⟩ := p.bound i
    refine ⟨C+k,fun x => (norm_add_le ..).trans (add_le_add (hC _) ?_)⟩
    apply (norm_sum_le ..).trans
    have he (j : Fin k) : ‖if i=l j then fraction (x.2 j) else 0‖ ≤ 1 := by
      split
      · exact fraction_bound _
      · simp
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he j)

theorem marked_vec (s : S) (q : L → V) (t : Fin k → ℝ) :
    (markedPath p l).vec ((s,t),q) = p.vec (s,q) + ∑ j,fraction (t j) • q (l j) := by
  simp only [PathData.vec,markedPath,add_smul,Finset.sum_add_distrib,Finset.sum_smul,←add_assoc]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (l j)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem marked_point (s : S) (q : L → V) (t : Fin k → ℝ) :
    point ((markedPath p l).vec ((s,t),q)) =
      point (p.vec (s,q)) + ∑ j,fraction (t j) • point (q (l j)) := by
  rw [marked_vec]
  change spaceProjection _ = spaceProjection _ + ∑ j,fraction (t j) • spaceProjection (q (l j))
  rw [map_add,map_sum]
  simp only [map_smul]

end UV.BoxLimit