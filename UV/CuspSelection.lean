import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Simultaneous spectral choices over the physical half-open depth interval.
Every nonempty Borel fibre admits an a.e. measurable choice for the *given*
finite depth law. No simplicity or ordering of the eigenvalues is required. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory PiNat Set Filter

abbrev Depth := Set.Ioc (0:ℝ) 1

private abbrev Code := ℕ → ℕ

variable (μ : Measure Depth) (p : Code → Depth)

private def piece (n : ℕ) (u : Code) : Set Depth :=
  toMeasurable μ (p '' cylinder u n) ∩ closure (p '' cylinder u n)

private theorem meas_piece (n : ℕ) (u : Code) : MeasurableSet (piece μ p n u) :=
  (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet

private theorem in_piece (n : ℕ) (u : Code) : p '' cylinder u n ⊆ piece μ p n u :=
  subset_inter (subset_toMeasurable _ _) subset_closure

private theorem child_ae [IsFiniteMeasure μ] (n : ℕ) (u : Code) :
    ∀ᵐ x ∂μ, x ∈ piece μ p n u → ∃ k, x ∈ piece μ p (n+1) (Function.update u n k) := by
  let U := ⋃ k, piece μ p (n+1) (Function.update u n k)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => meas_piece _ _ _ _
  have sub : p '' cylinder u n ⊆ U := by
    rw [← iUnion_cylinder_update u n, image_iUnion]
    exact iUnion_mono fun k => in_piece μ p _ _
  rw [ae_iff]
  refine measure_mono_null (t := toMeasurable μ (p '' cylinder u n) ∩ Uᶜ) ?_ ?_
  · intro x hx
    simp only [mem_setOf_eq, _root_.not_imp] at hx
    exact ⟨hx.1.1,fun h => hx.2 (mem_iUnion.mp h)⟩
  · rw [Measure.measure_toMeasurable_inter hU.compl (measure_ne_top μ _),
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left sub),measure_empty]

private structure Prefix (n : ℕ) where
  seq : Depth → Code
  meas : Measurable seq
  small : (range seq).Countable
  good : ∀ᵐ x ∂μ, x ∈ piece μ p n (seq x)

variable [IsFiniteMeasure μ]

private theorem advance {n : ℕ} (a : Prefix μ p n) :
    ∃ b : Prefix μ p (n+1), ∀ x i, i < n → b.seq x i = a.seq x i := by
  classical
  let P := fun x k => x ∈ piece μ p (n+1) (Function.update (a.seq x) n k)
  have hP (k : ℕ) : Measurable (fun x => P x k) := by
    rw [← measurableSet_setOf]
    have e : {x | P x k} = ⋃ u ∈ range a.seq, (a.seq ⁻¹' {u}) ∩
        piece μ p (n+1) (Function.update u n k) := by
      ext x
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
      exact ⟨fun h => ⟨a.seq x,mem_range_self x,rfl,h⟩,fun ⟨u,_,h,h'⟩ => by subst u; exact h'⟩
    rw [e]
    exact MeasurableSet.biUnion a.small fun u _ =>
      (a.meas (measurableSet_singleton u)).inter (meas_piece _ _ _ _)
  let Q := fun x k => P x k ∨ ¬ ∃ i, P x i
  have hQ : ∀ x, ∃ k, Q x k := by
    intro x
    by_cases h : ∃ k, P x k
    · exact ⟨h.choose,Or.inl h.choose_spec⟩
    · exact ⟨0,Or.inr h⟩
  let K := fun x => Nat.find (hQ x)
  have mK : Measurable K := measurable_find hQ fun k =>
    measurableSet_setOf.mpr ((hP k).or (Measurable.exists hP).not)
  let f := fun x => Function.update (a.seq x) n (K x)
  have fm : Measurable f := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i=n
    · subst i
      simpa only [f,Function.update_self] using mK
    · simp only [f,Function.update_of_ne hi]
      exact a.meas.eval
  have fc : (range f).Countable := by
    refine ((a.small.prod (countable_univ : (univ : Set ℕ).Countable)).image
      (fun q => Function.update q.1 n q.2)).mono ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(a.seq x,K x),⟨mem_range_self _,trivial⟩,rfl⟩
  have fg : ∀ᵐ x ∂μ, x ∈ piece μ p (n+1) (f x) := by
    letI := a.small.to_subtype
    have hall := ae_all_iff.mpr (fun u : range a.seq => child_ae μ p n u.val)
    filter_upwards [hall,a.good] with x hx hg
    have existsP : ∃ k, P x k := hx ⟨a.seq x,mem_range_self _⟩ hg
    exact (Nat.find_spec (hQ x)).resolve_right (not_not.mpr existsP)
  exact ⟨⟨f,fm,fc,fg⟩,fun _ i hi => Function.update_of_ne hi.ne _ _⟩


private theorem ae_inverse (hp : Continuous p) (onto : Function.Surjective p) :
    ∃ f : Depth → Code, Measurable f ∧ ∀ᵐ x ∂μ, p (f x) = x := by
  let a : Prefix μ p 0 := {
    seq := fun _ _ => 0
    meas := measurable_const
    small := by simp
    good := Eventually.of_forall fun x => in_piece μ p 0 _ (by
      obtain ⟨y,rfl⟩ := onto x
      exact ⟨y,by simp,rfl⟩) }
  let A : (n : ℕ) → Prefix μ p n :=
    Nat.rec (motive := fun n => Prefix μ p n) a fun _ b => (advance μ p b).choose
  have stable (n : ℕ) (x : Depth) (i : ℕ) (hi : i<n) :
      (A (n+1)).seq x i = (A n).seq x i := (advance μ p (A n)).choose_spec x i hi
  let f := fun x i => (A (i+1)).seq x i
  have limit (x : Depth) (i n : ℕ) (h : i < n) : f x i = (A n).seq x i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (stable n x i hn).symm
  refine ⟨f,measurable_pi_lambda _ fun i => (A (i+1)).meas.eval,?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => (A n).good)] with x hx
  by_contra ne
  obtain ⟨U,V,hU,hV,hu,hv,hdis⟩ := t2_separation ne
  obtain ⟨n,hn⟩ := exists_disjoint_cylinder (hU.preimage hp).isClosed_compl
    (x:=f x) (not_not.mpr hu)
  obtain ⟨z,hz,y,hy,ey⟩ := mem_closure_iff.mp (hx n).2 V hV hv
  have hmem : y ∈ cylinder (f x) n := mem_cylinder_iff.mpr fun i hi =>
    (mem_cylinder_iff.mp hy i hi).trans (limit x i n hi).symm
  have hyu : p y ∈ U := by
    by_contra h
    exact disjoint_left.mp hn h hmem
  exact disjoint_left.mp hdis (ey ▸ hyu) hz

/-- A simultaneous choice in every fibre, measurable for the completed
finite depth law, even at eigenvalue crossings. -/
theorem ae_select {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Depth) [IsFiniteMeasure ν]
    (R : Set (Depth × Y)) (hR : MeasurableSet R) (htot : ∀ r, ∃ y, (r,y) ∈ R) :
    ∃ f : Depth → Y, AEMeasurable f ν ∧ ∀ r, (r,f r) ∈ R := by
  classical
  letI : StandardBorelSpace Depth := measurableSet_Ioc.standardBorel
  have ha := hR.analyticSet_image measurable_id
  rw [image_id, AnalyticSet] at ha
  rcases ha with he|⟨g,hg,e⟩
  · obtain ⟨y,hy⟩ := htot ⟨1,zero_lt_one,le_rfl⟩
    exact False.elim (he ▸ hy : (_,y) ∈ (∅ : Set (Depth × Y)))
  have onto : Function.Surjective (fun c => (g c).1) := by
    intro x
    obtain ⟨y,hy⟩ := htot x
    rw [← e] at hy
    obtain ⟨c,hc⟩ := hy
    exact ⟨c,congrArg Prod.fst hc⟩
  obtain ⟨f,hf,af⟩ := ae_inverse ν _ hg.fst onto
  let F := fun x => if (g (f x)).1 = x then (g (f x)).2 else (htot x).choose
  refine ⟨F,(hg.snd.measurable.comp hf).aemeasurable.congr ?_,?_⟩
  · filter_upwards [af] with x hx
    exact (if_pos hx : F x = _).symm
  · intro x
    unfold F
    split
    · next h =>
        have hm : g (f x) ∈ R := e ▸ mem_range_self _
        exact (show (x,(g (f x)).2) = g (f x) from Prod.ext h.symm rfl).symm ▸ hm
    · exact (htot x).choose_spec

end UV.ThermalPair.Smeared.Interaction.Cube
