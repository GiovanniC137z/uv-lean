import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import UV.CTFinishJets

/-! The same product of uniform chord fractions serves every term
in the differentiated sum. Restriction to distinct labels preserves
the product law, and disjoint sets of marks integrate independently
without permuting the matrix factors. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open ProbabilityTheory

def segment : Measure ℝ := volume.restrict (Icc 0 1)

instance segment_prob : IsProbabilityMeasure segment := ⟨by simp [segment,Real.volume_Icc]⟩

def cube (L : Type) [Fintype L] : Measure (L → ℝ) := Measure.pi (fun _ => segment)

instance cube_prob (L : Type) [Fintype L] : IsProbabilityMeasure (cube L) := by
  unfold cube
  infer_instance

variable {L K : Type} [Fintype L] [Fintype K]

theorem cube_eval (i : L) : MeasurePreserving (Function.eval i) (cube L) segment :=
  measurePreserving_eval (fun _ => segment) i

theorem cube_ae : ∀ᵐ t ∂cube L,∀ i,t i∈Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  have h : ∀ᵐ x ∂segment,x∈Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact (cube_eval i).quasiMeasurePreserving.ae h

theorem cube_coordinates {j : K → L} (hj : Function.Injective j) :
    MeasurePreserving (fun t : L → ℝ => fun i => t (j i)) (cube L) (cube K) := by
  have hi : iIndepFun (fun i (t : L → ℝ) => t i) (cube L) :=
    iIndepFun_pi (μ:=fun _ : L => segment) (X:=fun _ => id)
      (fun _ => aemeasurable_id)
  have hd : iIndepFun (fun i (t : L → ℝ) => t (j i)) (cube L) := hi.precomp hj
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply _),?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (f:=fun i (t : L → ℝ) => t (j i))
    (fun i => (measurable_pi_apply _).aemeasurable)).mp hd
  exact h.trans (congrArg Measure.pi (funext fun i => (cube_eval (j i)).map_eq))

def splice (g : L → Prop) [DecidablePred g] (z : (L → ℝ) × (L → ℝ)) (i : L) :=
  if g i then z.1 i else z.2 i

theorem cube_splice (g : L → Prop) [DecidablePred g] :
    MeasurePreserving (splice g) ((cube L).prod (cube L)) (cube L) := by
  let j : L → L ⊕ L := fun i => if g i then .inl i else .inr i
  have hj : Function.Injective j := by
    intro a b h
    simpa [j,apply_ite (Sum.elim id id)] using congrArg (Sum.elim id id) h
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : L ⊕ L => ℝ)
  have he : MeasurePreserving e (cube (L ⊕ L)) ((cube L).prod (cube L)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => segment)
  have hp := (cube_coordinates hj).comp he.symm
  have hx : splice g=(fun t : L ⊕ L → ℝ => fun i => t (j i)) ∘ e.symm := by
    funext z i
    by_cases h : g i
    · simp only [Function.comp_apply,j,splice,if_pos h];rfl
    simp only [Function.comp_apply,j,splice,if_neg h];rfl
  rw [hx]
  exact hp

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [Fintype K] [NormedSpace ℝ A] in
theorem cube_integrable {F : (L → ℝ) → A} (h : Continuous F) :
    Integrable F (cube L) := by
  have hc : IsCompact (Set.pi univ (fun _ : L => Icc (0:ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B,hB⟩ := hc.bddAbove_image h.norm.continuousOn
  exact (integrable_const B).mono' h.aestronglyMeasurable
    (cube_ae.mono fun t ht => hB (mem_image_of_mem _ (show t∈Set.pi univ (fun _ : L => Icc (0:ℝ) 1) from fun i _ => ht i)))

theorem cube_restrict {F : (K → ℝ) → A} (h : Continuous F)
    {j : K → L} (hj : Function.Injective j) :
    (∫ t,F (fun i => t (j i)) ∂cube L)=∫ t,F t ∂cube K := by
  have hp := cube_coordinates hj
  rw [←hp.map_eq,integral_map hp.measurable.aemeasurable h.aestronglyMeasurable]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

theorem split_contacts (g : L → Prop) [DecidablePred g]
    {F G : (L → ℝ) → R} (hf : Continuous F) (hg : Continuous G)
    (hF : ∀ t v,(∀ i,g i → t i=v i) → F t=F v)
    (hG : ∀ t v,(∀ i,¬g i → t i=v i) → G t=G v) :
    (∫ t,F t*G t ∂cube L)=(∫ t,F t ∂cube L)*(∫ t,G t ∂cube L) := by
  have hp := cube_splice g
  have he : (∫ t,F t*G t ∂cube L)=
      ∫ z,F z.1*G z.2 ∂(cube L).prod (cube L) := by
    calc
      _ = ∫ z,F (splice g z)*G (splice g z) ∂(cube L).prod (cube L) := by
        conv_lhs => rw [←hp.map_eq]
        rw [integral_map hp.measurable.aemeasurable
          (hf.mul hg).aestronglyMeasurable]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hF (splice g z) z.1 (fun i hi => if_pos hi),hG (splice g z) z.2 (fun i hi => if_neg hi)]
  rw [he,integral_prod _ ((cube_integrable hf).mul_prod (cube_integrable hg))]
  simp_rw [integral_const_mul_of_integrable (cube_integrable hg)]
  exact integral_mul_const_of_integrable (cube_integrable hf)

end UV.BoxLimit.Source
