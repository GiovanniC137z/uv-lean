import UV.HeatLinkChiralDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Semicontinuous

/-! Continuity of the positive chiral Fredholm expansion with moving
Hilbert–Schmidt columns. The column costs need no fixed summable pointwise majorant. -/

noncomputable section
open Filter Real UV.SectorPlane Set
open scoped Topology
namespace UV.HeatLinkDeterminant

private theorem lower_sum {X I : Type*} [TopologicalSpace X] (f : I → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (hpos : ∀ i x, 0≤f i x) (hs : ∀ x, Summable (fun i => f i x)) :
    LowerSemicontinuous (fun x => ∑' i, f i x) := by
  intro x a ha
  obtain ⟨S,hS⟩ := (((hs x).hasSum.eventually (lt_mem_nhds ha))).exists
  have hc := (continuous_finset_sum S (fun i _ => hf i)).continuousAt (x := x)
  exact (hc.tendsto.eventually (lt_mem_nhds hS)).mono fun y hy =>
    hy.trans_le ((hs y).sum_le_tsum S (fun i _ => hpos i y))

private theorem continuous_subseries {X I : Type*} [TopologicalSpace X] (f g : I → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hpos : ∀ i x, 0≤f i x) (hb : ∀ i x, f i x≤g i x) (hs : ∀ x, Summable (fun i => g i x))
    (hc : Continuous (fun x => ∑' i, g i x)) :
    Continuous (fun x => ∑' i, f i x) := by
  let F := fun x => ∑' i, f i x
  let G := fun x => ∑' i, g i x
  let D := fun i x => g i x-f i x
  have hF (x) := (hs x).of_nonneg_of_le (fun i => hpos i x) (fun i => hb i x)
  have hsum (x) : (∑' i, D i x)=G x-F x := (hs x).tsum_sub (hF x)
  have hD := lower_sum D (fun i => (hg i).sub (hf i)) (fun i x => sub_nonneg.mpr (hb i x))
    (fun x => (hs x).sub (hF x))
  apply continuous_iff_lower_upperSemicontinuous.mpr
  refine ⟨lower_sum f hf hpos hF,?_⟩
  intro x a ha
  let ε := (a-F x)/3
  have hε : 0<ε := div_pos (sub_pos.mpr ha) (by norm_num)
  have h₁ := hc.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (G x) hε))
  have h₂ := hD x (G x-F x-ε) (by change G x-F x-ε < ∑' i, D i x; rw [hsum]; linarith)
  filter_upwards [h₁,h₂] with y hy hy'
  change G x-F x-ε < ∑' i, D i y at hy'
  rw [hsum] at hy'
  change G y < G x+ε at hy
  change F y<a
  dsimp only [ε] at *
  linarith

theorem chiral_vacuum_continuous {X I H : Type*} [TopologicalSpace X] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : X → I → H)
    (hv : ∀ i j, Continuous (fun x => inner ℂ (v x i) (v x j)))
    (hc : ∀ i, Continuous (fun x => ‖v x i‖^2))
    (hs : ∀ x, Summable (fun i => ‖v x i‖^2))
    (hT : Continuous (fun x => ∑' i, ‖v x i‖^2)) : Continuous (fun x => chiralVacuum (v x)) := by
  classical
  let a := fun i x => ‖v x i‖^2
  let l := fun i x => log (1+a i x)
  have ha (i) (x) : 0≤a i x := sq_nonneg _
  have hlpos (i) (x) : 0≤l i x := log_nonneg (le_add_of_nonneg_right (ha i x))
  have hl (i) (x) : l i x≤a i x := by
    simpa only [add_sub_cancel_left] using log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (ha i x)))
  have hlc : Continuous (fun x => ∑' i, l i x) := continuous_subseries l a
    (fun i => (continuous_const.add (hc i)).log (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (ha i x)).ne')) hc hlpos hl hs hT
  let g := fun (t : Finset I) x => ∏ i∈t, a i x
  have hgs (x) : Summable (fun t => g t x) := schur_finset_product_summable _ (fun i => ha i x) (hs x)
  have hge (x) : (∑' t, g t x) = exp (∑' i, l i x) := by
    rw [←tprod_one_add (f := fun i => a i x) (hgs x)]
    exact (rexp_tsum_eq_tprod (fun i => add_pos_of_pos_of_nonneg zero_lt_one (ha i x))
      ((hs x).of_nonneg_of_le (fun i => hlpos i x) (fun i => hl i x))).symm
  let f := fun (t : Finset I) x => ((Matrix.gram ℂ (fun i : t => v x i)).det).re
  have hfc (t : Finset I) : Continuous (f t) := by
    apply Complex.continuous_re.comp
    simp only [Matrix.det_apply,Matrix.gram,Matrix.of_apply,Units.smul_def,zsmul_eq_mul]
    exact continuous_finset_sum _ fun s _ => continuous_const.mul (continuous_finset_prod _ fun i _ => hv (s i) i)
  have hfpos (t : Finset I) (x) : 0≤f t x := (Complex.nonneg_iff.mp (Matrix.posSemidef_gram ℂ _).det_nonneg).1
  refine continuous_subseries f g hfc (fun t => continuous_finset_prod _ fun i _ => hc i) hfpos ?_ hgs ?_
  · intro t x
    exact (Complex.re_le_norm _).trans ((schur_mixed_gram_bound (fun i : t => v x i) (fun i : t => v x i)).trans_eq
      (by simpa only [a,g,pow_two] using Finset.prod_coe_sort t (fun i => ‖v x i‖*‖v x i‖)))
  · simp_rw [hge]
    exact continuous_exp.comp hlc

end UV.HeatLinkDeterminant
