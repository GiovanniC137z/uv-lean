import UV.SoftTorusExternalDifference

/-! Comparison of two moving samplings at common external momenta. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane Asymptotics
open scoped Classical Matrix.Norms.L2Operator Topology
namespace UV.HeatLinkMarks.Soft
variable {r : ℕ} {a m : ℝ}

structure Tracks (s : ℕ → ℝ) (f g : ℕ → ℂ) : Prop where
  first : f =O[atTop] s
  second : g =O[atTop] s
  diff : (fun n => f n-g n) =o[atTop] s

variable {s d : ℕ → ℝ} {f g x y : ℕ → ℂ}

theorem Tracks.mul (h : Tracks s f g) (k : Tracks d x y) :
    Tracks (fun n => s n*d n) (fun n => f n*x n) (fun n => g n*y n) :=
  ⟨h.first.mul k.first,h.second.mul k.second,
    ((h.diff.mul_isBigO k.first).add (h.second.mul_isLittleO k.diff)).congr_left (by intro n; ring)⟩

theorem tracks_limits {a : ℂ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 a)) :
    Tracks (fun _ => 1) f g :=
  ⟨hf.isBigO_one ℝ,hg.isBigO_one ℝ,(isLittleO_one_iff ℝ).mpr (by simpa using hf.sub hg)⟩

theorem tracks_product {ι : Type*} [Fintype ι] (s : ℕ → ι → ℝ) (f g : ℕ → ι → ℂ)
    (h : ∀ i,Tracks (s · i) (f · i) (g · i)) :
    Tracks (fun n => ∏ i,s n i) (fun n => ∏ i,f n i) (fun n => ∏ i,g n i) := by
  generalize (Finset.univ : Finset ι) = T
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact tracks_limits tendsto_const_nhds tendsto_const_nhds
  | @insert i T hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

private theorem trace_growth (hr : 0<r) (ha : 0<a) (hm : 0<m) (S : Finset (Fin r))
    (u : ℕ → Fin r → UnitVector K) (q : ℕ → Q r) :
    (fun n => (loopMatrix a m (u n) (q n)).trace) =O[atTop] (fun n => externalScale S (q n)) := by
  obtain ⟨B,hB,H⟩ := integrated_massJet_soft hr hm ha
  apply IsBigO.of_bound (4*B)
  refine Eventually.of_forall fun n => ?_
  rw [Real.norm_of_nonneg (externalScale_nn ..),mul_assoc]
  apply (wilson_trace_le_opnorm _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (H (u n) (q n)).2.trans
  apply mul_le_mul_of_nonneg_left _ hB
  rw [← Finset.prod_mul_prod_compl S]
  exact mul_le_of_le_one_right (externalScale_nn ..)
    (Finset.prod_le_one (fun _ _ => w_nn _) (fun _ _ => min_le_left ..))

theorem tracks_vertex (hr : 0<r) (ha : 0<a) (hm : 0<m) (e : ℝ) (S : Finset (Fin r))
    (u : ℕ → Fin r → UnitVector K) (q p : ℕ → Q r) (b : Q r)
    (hq : Tendsto q atTop (𝓝 b)) (hp : Tendsto p atTop (𝓝 b))
    (he : ∀ n,∀ j∈S,q n j=p n j) :
    Tracks (fun n => externalScale S (p n))
      (fun n => heatLogVertex a m e (u n) (q n)) (fun n => heatLogVertex a m e (u n) (p n)) := by
  let W := fun z : Q r => ((e^r * ((2*π)^4)⁻¹ * ∏ j,exp (-(a*‖z j‖)) : ℝ):ℂ)
  have hw : Continuous W := by unfold W; fun_prop
  have ht := tracks_limits (hw.continuousAt.tendsto.comp hq) (hw.continuousAt.tendsto.comp hp)
  let A := fun (z : ℕ → Q r) n => (loopMatrix a m (u n) (z n)).trace
  have hh : Tracks (fun n => externalScale S (p n)) (A q) (A p) := by
    refine ⟨(trace_growth hr ha hm S u q).congr_right (fun n => Finset.prod_congr rfl
      fun j hj => congrArg w (he n j hj)),trace_growth hr ha hm S u p,?_⟩
    obtain ⟨C,_,H⟩ := loopMatrix_shift hr ha hm S
    have hsum : Tendsto (fun n => 4*(C*(∑ i∈Sᶜ,w (q n i-p n i)))) atTop (𝓝 0) := by
      have hw' : Continuous w := by unfold w; fun_prop
      have h : Tendsto (fun n => ∑ i∈Sᶜ,w (q n i-p n i)) atTop (𝓝 (∑ _i∈Sᶜ,w (0:K))) := by
        apply tendsto_finset_sum
        intro i _
        have hd := (tendsto_pi_nhds.mp hq i).sub (tendsto_pi_nhds.mp hp i)
        rw [sub_self] at hd
        exact hw'.continuousAt.tendsto.comp hd
      simpa [w] using (h.const_mul C).const_mul 4
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [hsum.eventually (gt_mem_nhds hε)] with n hn
    unfold A
    rw [←Matrix.trace_sub,Real.norm_of_nonneg (externalScale_nn ..)]
    apply (wilson_trace_le_opnorm _).trans
    apply (mul_le_mul_of_nonneg_left (H (u n) (p n) (q n) (he n)) (by norm_num : (0:ℝ)≤4)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt hn) (externalScale_nn ..)
  simpa only [one_mul] using ht.mul hh

end UV.HeatLinkMarks.Soft
