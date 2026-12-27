import UV.ZeroHeatLift
import UV.HeatLinkMassiveInverse

/-! Derivatives are periodized over every lift before passing to a
Hilbert matrix. The only field norm in these bounds is the uniform
norm of the smooth transverse readout. -/

noncomputable section
open MeasureTheory Filter Real UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open scoped RealInnerProductSpace
namespace UV.BoundedHop

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

structure Field where
  A : V → V
  ha : Continuous A
  M : ℝ
  hm : 0 ≤ M
  hb : ∀ x, ‖A x‖ ≤ M

variable (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0 < σ) (F : Field)

def wider (hs : 0 < σ) : 0 < 2*σ := mul_pos two_pos hs

def liftSum := (uniform_lift_sum b (wider hs)).choose

theorem lift_sum_pos : 0 ≤ liftSum b hs := (uniform_lift_sum b (wider hs)).choose_spec.1

def cost (n : ℕ) := liftCost σ n * liftSum b hs

theorem cost_nonneg (n : ℕ) : 0 ≤ cost b hs n :=
  mul_nonneg (lift_cost_pos σ n) (lift_sum_pos b hs)

def entry (n : ℕ) (σ e : ℝ) (x y : V) (i j : Fin 4) :=
  ∑' w : NormalReciprocalLattice b, marked n σ e F.A x ((w:V)+(y-x)) i j

include hs in
theorem entry_zero (e : ℝ) (x y : V) (i j : Fin 4) :
    entry b F 0 σ e x y i j = endpointSpin b σ e F.A x y (i,j) := by
  rw [entry_sum b hs]
  simp [entry,marked]

include hs in
theorem entry_budget (n : ℕ) (e : ℝ) (x y : V) (i j : Fin 4) :
    HasSum (fun w : NormalReciprocalLattice b => marked n σ e F.A x ((w:V)+(y-x)) i j)
      (entry b F n σ e x y i j) ∧
    ‖entry b F n σ e x y i j‖ ≤ F.M^n * cost b hs n := by
  obtain ⟨hsu,hb⟩ := (uniform_lift_sum b (wider hs)).choose_spec.2 (y-x)
  have hn := F.hm
  have hc := lift_cost_pos σ n
  have hg := hsu.mul_left (F.M^n * liftCost σ n)
  have h := hg.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun w : NormalReciprocalLattice b => mark_estimate hs F.hm F.hb n e x ((w:V)+(y-x)) i j)
  refine ⟨h.of_norm.hasSum, (norm_tsum_le_tsum_norm h).trans ?_⟩
  apply (h.tsum_le_tsum (fun w : NormalReciprocalLattice b => mark_estimate hs F.hm F.hb n e x ((w:V)+(y-x)) i j) hg).trans
  rw [tsum_mul_left,cost,← mul_assoc (F.M^n) (liftCost σ n) (liftSum b hs)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

include hs in
theorem entry_error (n : ℕ) (e h : ℝ) (x y : V) (i j : Fin 4) :
    ‖entry b F n σ (e+h) x y i j - entry b F n σ e x y i j -
      h • entry b F (n+1) σ e x y i j‖ ≤
      (3 * F.M^(n+2) * cost b hs (n+2)) * ‖h‖^2 := by
  obtain ⟨hsu,hb⟩ := (uniform_lift_sum b (wider hs)).choose_spec.2 (y-x)
  let f := fun n e (w : NormalReciprocalLattice b) => marked n σ e F.A x ((w:V)+(y-x)) i j
  let g := fun w => f n (e+h) w - f n e w - h • f (n+1) e w
  have H := (((entry_budget b hs F n (e+h) x y i j).1.sub
    (entry_budget b hs F n e x y i j).1).sub
    ((entry_budget b hs F (n+1) e x y i j).1.const_smul h))
  have up := (hsu.mul_left (F.M^(n+2) * liftCost σ (n+2))).mul_left (3*‖h‖^2)
  have hn := F.hm
  have hc := lift_cost_pos σ (n+2)
  rw [← H.tsum_eq]
  change ‖∑' w, g w‖ ≤ _
  refine (norm_tsum_le_tsum_norm H.summable.norm).trans ((H.summable.norm.tsum_le_tsum
    (fun w : NormalReciprocalLattice b => mark_error hs F.hm F.hb n e h x ((w:V)+(y-x)) i j) up).trans ?_)
  rw [tsum_mul_left,tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ F.M^(n+2) * liftCost σ (n+2) by positivity))
      (show 0 ≤ 3*‖h‖^2 by positivity)).trans_eq
  unfold cost liftSum
  ring

theorem mark_continuous (n : ℕ) (σ e : ℝ) (i j : Fin 4) :
    Continuous (fun p : V × V => marked n σ e F.A p.1 p.2 i j) := by
  have c := F.ha
  have h : Continuous (fun p : V × V => line F.A p.1 p.2) := by
    unfold line
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  have hc := chord_continuous e c
  simp only [marked,liftedEntry,spinKernel,Matrix.smul_apply,diracSlash,Matrix.sum_apply]
  unfold density wilsonHeatWindow
  fun_prop

include hs in
theorem entry_measurable (n : ℕ) (e : ℝ) (i j : Fin 4) :
    Measurable (fun p : V × V => entry b F n σ e p.1 p.2 i j) := by
  let f := fun (w : NormalReciprocalLattice b) (p : V × V) =>
    marked n σ e F.A p.1 ((w:V)+(p.2-p.1)) i j
  have hm (w) : Continuous (f w) := by
    have hv : Continuous (fun p : V × V => (w:V)+(p.2-p.1)) := by fun_prop
    let g := fun p : V × V => (p.1,(w:V)+(p.2-p.1))
    have hg : Continuous g := continuous_fst.prodMk hv
    change Continuous ((fun p : V × V => marked n σ e F.A p.1 p.2 i j) ∘ g)
    exact Continuous.comp (mark_continuous F n σ e i j) hg
  refine measurable_of_tendsto_metrizable'
    (f:=fun s : Finset (NormalReciprocalLattice b) => fun p => ∑ w ∈ s, f w p) atTop ?_ ?_
  · exact fun s => Finset.measurable_sum s fun w _ => (hm w).measurable
  · exact tendsto_pi_nhds.mpr fun p => (entry_budget b hs F n e p.1 p.2 i j).1

def kernel (n : ℕ) (e : ℝ) : SlabKernel.Bounded SpinPoint where
  val x y := entry b F n σ e x.1 y.1 x.2 y.2
  measurable := by
    let f := fun p : (V × V) × (Fin 4 × Fin 4) => entry b F n σ e p.1.1 p.1.2 p.2.1 p.2.2
    have h : Measurable f := measurable_from_prod_countable_left (f := f) (fun ij =>
      entry_measurable b hs F n e ij.1 ij.2)
    let g := fun p : SpinPoint × SpinPoint => ((p.1.1,p.2.1),(p.1.2,p.2.2))
    have hg : Measurable g := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
    exact Measurable.comp (g := f) (f := g) h hg
  bound := F.M^n * cost b hs n
  nonneg := mul_nonneg (pow_nonneg F.hm _) (cost_nonneg b hs n)
  bounded x y := (entry_budget b hs F n e x.1 y.1 x.2 y.2).2

end UV.BoundedHop