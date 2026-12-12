import UV.SpinDepthContinuous

/-! Joint measurability in the common depth, all photon parameters and
the full charged loop, before taking the momentum integrals. -/
noncomputable section
open Matrix Real MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable (S : SpinClifford) (v : ℝ) {κ m : ℝ} (hκ : 0<κ) (hm : 0<m)
    (spacing : Fin 3 → ℝ) (hs : ∀ i,0<spacing i)
    {Q P K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
    (U : CTRootedSource Q P K) (hU : U.straight)

include hU in
theorem spin_route_continuous (t : ℝ) (ht : |t|≤1) (s : Q) (x : RootMomentum)
    (w : CTVariation P) (i j : K) :
    let D := spinDepthModel S v hκ hm spacing hs
    let A := fun r => (U.action (D.M r).rooted).source m (r := fun _ => t)
      measurable_const (fun _ => ht)
    Continuous (fun r => (A r).route s x w i j) := by
  intro D A
  have hg (l : K) : Continuous (fun r => (A r).green l s x) :=
    spin_inverse_continuous S v hκ hm spacing hs t (x + U.shift l s)
  induction w generalizing i with
  | root us =>
    simp only [CTShift.route]
    exact (hg i).mul (spin_hop_continuous S v hκ hm spacing hs U hU us i j s x)
  | add _ _ ha hb =>
    simp only [CTShift.route]
    exact (ha i).add (hb i)
  | neg _ ha =>
    simp only [CTShift.route]
    exact (ha i).neg
  | insert a us w ih =>
    simp only [CTShift.route]
    change Continuous (fun r => ∑ k ∈ Finset.univ.image (U.target i),
      (A r).green i s x * ctJet (a::us) ((A r).D i k s x) 0 * (A r).route s x w k j)
    exact continuous_finset_sum _ fun k _ =>
      ((hg i).mul (spin_operator_continuous S v hκ hm spacing hs U hU a us i k s x t)).mul (ih k)

private theorem ct_pulled_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : GradedMatterModel ι) (A : CTAction M.rooted Q P K) (us : List P) (k : K) (s : Q)
    (x : GradedChargedLoop) :
    let B := A.pulled M.mass (R := Q × ℝ) measurable_fst ct_interpolation_measurable ct_interpolation_abs
    A.torusCoefficient us k s x = ∫ t in Icc (0:ℝ) 1, B.density us k (s,t) (M.chargedPoint x) := by
  intro B
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  have h : ctInterpolation (s,t) = t := by
    simp only [ctInterpolation,min_eq_right ht.2,max_eq_right ht.1]
  dsimp only [B,CTShift.density]
  rw [CTAction.rootDensity,dif_pos ht,CTShift.density,CTAction.pulled_route]
  apply congrArg Matrix.trace
  apply A.route_congr
  exact h.symm

private theorem measurable_joint_integral (F : CTDepth → (Q × ℝ) × GradedChargedLoop → ℂ)
    (cont : ∀ z, Continuous (fun r => F r z)) (meas : ∀ r, Measurable (F r)) :
    Measurable (fun p : CTDepth × (Q × GradedChargedLoop) =>
      ∫ t in Icc (0:ℝ) 1, F p.1 ((p.2.1,t),p.2.2)) := by
  have joint : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable cont meas
  have mp : Measurable (fun p : (CTDepth × (Q × GradedChargedLoop)) × ℝ =>
      F p.1.1 ((p.1.2.1,p.2),p.1.2.2)) :=
    joint.comp (show Measurable (fun p : (CTDepth × (Q × GradedChargedLoop)) × ℝ =>
      (p.1.1,(p.1.2.1,p.2),p.1.2.2)) by fun_prop)
  exact (mp.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Icc 0 1))).measurable

private theorem measurable_torus_of_route {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : CTDepth → GradedMatterModel ι) (us : List P) (k : K)
    (hc : ∀ (t : ℝ) (ht : |t|≤1) (s : Q) (x : GradedChargedLoop), Continuous (fun r =>
      ((U.action (M r).rooted).source (M r).mass (r := fun _ => t)
        measurable_const (fun _ => ht)).route s ((M r).chargedPoint x) (CTVariation.mixed us) k k)) :
    Measurable (fun p : CTDepth × (Q × GradedChargedLoop) =>
      (U.action (M p.1).rooted).torusCoefficient (M:=M p.1) us k p.2.1 p.2.2) := by
  let A := fun r => U.action (M r).rooted
  let B := fun r => (A r).pulled (M r).mass (R := Q × ℝ) measurable_fst ct_interpolation_measurable
    ct_interpolation_abs
  let F := fun r (z : (Q × ℝ) × GradedChargedLoop) =>
    (B r).density us k z.1 ((M r).chargedPoint z.2)
  have cont (z : (Q × ℝ) × GradedChargedLoop) : Continuous (fun r => F r z) := by
    have ht : Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ) :=
      (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.continuous
    simp only [F,B,CTShift.density,CTAction.pulled_route]
    exact ht.comp (hc _ (ct_interpolation_abs z.1) z.1.1 z.2)
  have meas (r) : Measurable (F r) :=
    (ct_torus_loop_bounds (M r) ct_interpolation_measurable ct_interpolation_abs
      ((B r).expansion us k)).1
  have eq : (fun p : CTDepth × (Q × GradedChargedLoop) =>
      (U.action (M p.1).rooted).torusCoefficient (M:=M p.1) us k p.2.1 p.2.2) =
      (fun p => ∫ t in Icc (0:ℝ) 1, F p.1 ((p.2.1,t),p.2.2)) :=
    funext fun p => ct_pulled_integral (M p.1) (A p.1) us k p.2.1 p.2.2
  rw [eq]
  exact measurable_joint_integral F cont meas

include hU in
theorem spin_torus_measurable (us : List P) (k : K) :
    let D := spinDepthModel S v hκ hm spacing hs
    Measurable (fun p : CTDepth × (Q × GradedChargedLoop) =>
      (U.action (D.M p.1).rooted).torusCoefficient (M:=D.M p.1) us k p.2.1 p.2.2) := by
  intro D
  apply measurable_torus_of_route U D.M us k
  intro t ht s x
  exact spin_route_continuous S v hκ hm spacing hs U hU t ht s
    (x.1,repairTorusMomentum (spacing 0) (spacing 1) (spacing 2) x.2) (CTVariation.mixed us) k k

end UV.SectorPlane
