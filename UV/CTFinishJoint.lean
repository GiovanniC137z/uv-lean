import UV.CTFinishPrepared

/-! Actual source derivatives, including normalization and all electric
contacts, sewn against the continuum photon factors. A soft weight
is extracted as a multiplication identity, never by dividing by a
possibly zero transverse momentum. -/

noncomputable section
open MeasureTheory Matrix Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
  {H : RootedHopping ι} {m : ℝ}

namespace CTAction

variable (A : CTAction H Q P K)

theorem route_congr {r t : Q → ℝ} (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1)
    (ht : Measurable t) (hJ : ∀ s, |t s| ≤ 1) (s : Q) (he : r s = t s) (x : RootMomentum)
    (w : CTVariation P) (i j : K) :
    (A.source m hr hI).route s x w i j = (A.source m ht hJ).route s x w i j := by
  have hR (l : K) : (A.source m hr hI).green l s x = (A.source m ht hJ).green l s x := by
    change H.inverse m (r s) (x+A.shift l s) = H.inverse m (t s) (x+A.shift l s)
    rw [he]
  have hD (l l' : K) : (A.source m hr hI).D l l' s x = (A.source m ht hJ).D l l' s x := by
    change A.operator m r l l' s x = A.operator m t l l' s x
    unfold operator
    rw [he]
  induction w generalizing i with
  | root vs => rw [CTShift.route,CTShift.route,hR]; rfl
  | neg _ ha => exact congrArg Neg.neg (ha i)
  | add _ _ ha hb => exact congrArg₂ (· + ·) (ha i) (hb i)
  | insert v vs a ha =>
    rw [CTShift.route,CTShift.route]
    apply Finset.sum_congr rfl
    intro l _
    rw [hR,hD,ha]

theorem rootDensity_eq {r : Q → ℝ} (hr : Measurable r) (hI : ∀ s, r s ∈ Icc (0:ℝ) 1)
    (us : List P) (k : K) (s : Q) (x : RootMomentum) :
    A.rootDensity m us k s x (r s) =
      (A.source m hr (fun z => by rw [abs_of_nonneg (hI z).1]; exact (hI z).2)).density us k s x := by
  rw [rootDensity,dif_pos (hI s),CTShift.density,CTShift.density]
  apply congrArg Matrix.trace
  apply A.route_congr
  rfl

theorem rootDensity_soft (hm : 0 < m) (us : List (Option OSFourSpace × P)) (k : K)
    (s : Q) (x : RootMomentum) (t : ℝ) :
    A.rootDensity m (us.map fun u => ctSoft u.1 • u.2) k s x t =
      (us.map fun u => ctSoft u.1).prod • A.rootDensity m (us.map Prod.snd) k s x t := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · let hI : ∀ _ : Q, |t| ≤ 1 := fun _ => by rw [abs_of_nonneg ht.1]; exact ht.2
    let U := A.source m (r := fun _ => t) measurable_const hI
    let d := fun (_ : Q) (_ : RootMomentum) (_ : P) => (1:ℂ)
    have hd : ∀ z p, ContinuousAt (d z p) 0 := fun _ _ => continuousAt_const
    have h0 : ∀ z p, d z p 0 ≠ 0 := fun _ _ => one_ne_zero
    let vs := us.map fun u => ctSoft u.1 • u.2
    let ws := us.map Prod.snd
    let S := U.needed (.mixed vs) k ∪ U.needed (.mixed ws) k
    have hk : k ∈ S := Finset.mem_union_left _ (U.mem_needed (.mixed vs) k)
    rw [rootDensity,rootDensity,dif_pos ht,dif_pos ht]
    change U.density vs k s x = _ • U.density ws k s x
    rw [← U.section_eq hm vs k hd h0 (S := S) Finset.subset_union_left,
      ← U.section_eq hm ws k hd h0 (S := S) Finset.subset_union_right,
      CTShift.sectionDensity,CTShift.sectionDensity,dif_pos hk,dif_pos hk]
    exact ctJet_rescale _ _ _
  · simp [rootDensity,ht]

end CTAction

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

theorem ct_action_soft_factors
    (hm : 0<m) (U : C → CTAction H Q P K) (us : C → List (Option OSFourSpace × P))
    (k : C → K) (w : Q → ℂ) (r : C → Q → ℝ) (z : Q × (C → RootMomentum)) :
    UV.wilsonJointFactors w
      (fun i s x => (U i).rootDensity m ((us i).map fun u => ctSoft u.1 • u.2) (k i) s x (r i s)) z =
    (∏ i, ((((us i).map fun u => ctSoft u.1).prod : ℝ) : ℂ)) *
      UV.wilsonJointFactors w (fun i s x =>
        (U i).rootDensity m ((us i).map Prod.snd) (k i) s x (r i s)) z := by
  simp only [UV.wilsonJointFactors,CTAction.rootDensity_soft _ hm,Complex.real_smul,Finset.prod_mul_distrib]
  ring

/-- Each component contributes a stabilized, normalized derivative.
The common finite measure may include all independent λ variables,
radial parameters and straight-link fractions. -/
theorem ct_action_graph_absolute [Nonempty ι]
    {v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1)
    (U : C → CTAction H (S × (B.Chord → OSFourSpace)) P K)
    (us : C → List P) (k : C → K) :
    Integrable (UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
        (fun i s x => (U i).rootDensity m (us i) (k i) s x (r i s)))
      ((μ.prod (Measure.pi fun _ : B.Chord => volume)).prod (Measure.pi fun _ : C => (volume : Measure RootMomentum))) := by
  have h (i s) : |r i s| ≤ 1 := by rw [abs_of_nonneg (hI i s).1]; exact (hI i s).2
  simp only [fun i => (U i).rootDensity_eq (m := m) (hr i) (hI i)]
  exact ct_stabilized_graph_absolute hm c hv ha B b line μ hr h
    (fun i => (U i).source m (hr i) (h i)) us k

end UV.SectorPlane
