import UV.HeatLinkContactRemainder

/-! Periodization of each mixed coefficient and its quadratic error at fixed positive width. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {σ : ℝ} (hs : 0<σ) (e : ℝ)
variable (S : List (Connection b)) (F B : Connection b)
open UV.RelativeSoft.Chord

def cell (σ e : ℝ) (S : List (Connection b)) (F : Connection b) (x y : SpinPoint) :=
  ∑' w : Net b,lift σ e S F x.1 ((w:V)+(y.1-x.1)) x.2 y.2

include hs in
theorem total (x y : SpinPoint) :
    HasSum (fun w : Net b => lift σ e S F x.1 ((w:V)+(y.1-x.1)) x.2 y.2)
      (cell σ e S F x y) ∧
    ‖cell σ e S F x y‖ ≤ scale e S * UV.BoundedHop.cost b hs S.length := by
  obtain ⟨hi,hb⟩ := (uniform_lift_sum b (wider hs)).choose_spec.2 (y.1-x.1)
  have g := hi.mul_left (scale e S * liftCost σ S.length)
  have h (w : Net b) := lift_le hs e S F x.1 ((w:V)+(y.1-x.1)) x.2 y.2
  have u := g.of_nonneg_of_le (fun _ => norm_nonneg _) h
  refine ⟨u.of_norm.hasSum,(norm_tsum_le_tsum_norm u).trans ((u.tsum_le_tsum h g).trans ?_)⟩
  rw [tsum_mul_left,UV.BoundedHop.cost,←mul_assoc (scale e S)]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (scale_nn _ _) (lift_cost_pos σ _))

theorem cont (i j : Fin 4) :
    Continuous (fun p : V × V => lift σ e S F p.1 p.2 i j) := by
  induction S with
  | nil =>
    simpa only [lift,factor,List.map_nil,List.prod_nil,one_mul,marked,pow_zero] using
      (mark_continuous F.toField 0 σ e i j)
  | cons A S ih =>
    have c := A.ha
    have h : Continuous (fun p : V × V => line A.A p.1 p.2) := by
      unfold line
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry;fun_prop
    simp_rw [prepend]
    exact (show Continuous (fun p : V × V => dot e A p.1 p.2) by
      unfold dot angleAt;fun_prop).mul ih

include hs in
theorem meas : Measurable (Function.uncurry (cell σ e S F)) := by
  apply Cover.spin_measurable
  intro i j
  let f := fun (w : Net b) (z : V × V) => lift σ e S F z.1 ((w:V)+(z.2-z.1)) i j
  have h (w : Net b) : Measurable (f w) :=
    ((cont (σ:=σ) e S F i j).comp
      (continuous_fst.prodMk (continuous_const.add (continuous_snd.sub continuous_fst)))).measurable
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Net b)))
    (fun T => Finset.measurable_sum T fun w _ => h w)
    (tendsto_pi_nhds.mpr fun p => (total hs e S F (p.1,i) (p.2,j)).1)

def K : SlabKernel.Bounded SpinPoint where
  val := cell σ e S F
  measurable := meas hs e S F
  bound := scale e S * UV.BoundedHop.cost b hs S.length
  nonneg := mul_nonneg (scale_nn _ _) (cost_nonneg b hs _)
  bounded x y := (total hs e S F x y).2

theorem error (t h : ℝ) (x y : SpinPoint) :
    ‖(K hs e S (shift F B (t+h))).val x y - (K hs e S (shift F B t)).val x y -
      h • (K hs e (B::S) (shift F B t)).val x y‖ ≤
    (3 * scale e (B::B::S) * UV.BoundedHop.cost b hs (B::B::S).length)*‖h‖^2 := by
  obtain ⟨hi,hb⟩ := (uniform_lift_sum b (wider hs)).choose_spec.2 (y.1-x.1)
  let U := B::B::S
  have a := ((total hs e S (shift F B (t+h)) x y).1.sub
    (total hs e S (shift F B t) x y).1).sub
    ((total hs e (B::S) (shift F B t) x y).1.const_smul h)
  let C := scale e U * liftCost σ U.length
  have z := (hi.mul_left C).mul_left (3*‖h‖^2)
  have r (w : Net b) := (quadratic (σ:=σ) e S F B x.1 ((w:V)+(y.1-x.1)) x.2 y.2 t h).trans
    (mul_le_mul_of_nonneg_left (lift_le hs e U F _ _ _ _) (by positivity))
  simp only [K]
  rw [←a.tsum_eq]
  apply (norm_tsum_le_tsum_norm a.summable.norm).trans ((a.summable.norm.tsum_le_tsum r z).trans ?_)
  rw [tsum_mul_left,tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (scale_nn e U) (lift_cost_pos σ U.length)))
    (show 0 ≤ 3*‖h‖^2 by positivity)).trans_eq
  unfold UV.BoundedHop.cost liftSum
  dsimp only [U]
  ring


end UV.SlabPhoton.Contact
