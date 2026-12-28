import UV.ZeroHeatRestore

/-! Derivatives along a physical Wilson probe in the presence
of an independent real background. The background contributes only
a phase of norm one. All winding lifts are retained. -/

noncomputable section
open MeasureTheory Filter Real UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open UV.BoundedHop UV.WilsonCharge UV.CellSpectrum
open scoped RealInnerProductSpace ContDiff Topology
namespace UV.PhysicalShift

set_option maxHeartbeats 1400000

local notation "V" => OSFourSpace
variable (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0 < σ) (F G : UV.BoundedHop.Field) (offset : ℝ)

def dressed (n : ℕ) (σ t : ℝ) (x z : V) (i j : Fin 4) :=
  chordPhase offset G.A x z * marked n σ t F.A x z i j

theorem phase_norm (x z : V) : ‖chordPhase offset G.A x z‖ = 1 := by
  simp [chordPhase,Complex.norm_exp]

include hs in
theorem dressed_bound (n : ℕ) (t : ℝ) (x z : V) (i j : Fin 4) :
    ‖dressed F G offset n σ t x z i j‖ ≤ F.M^n * liftCost σ n * liftSize (2*σ) z := by
  rw [dressed,norm_mul,phase_norm,one_mul]
  exact mark_estimate hs F.hm F.hb n t x z i j

include hs in
theorem dressed_error (n : ℕ) (t h : ℝ) (x z : V) (i j : Fin 4) :
    ‖dressed F G offset n σ (t+h) x z i j - dressed F G offset n σ t x z i j -
      h • dressed F G offset (n+1) σ t x z i j‖ ≤
      (3*‖h‖^2) * (F.M^(n+2) * liftCost σ (n+2) * liftSize (2*σ) z) := by
  simp only [dressed,←mul_sub,←mul_smul_comm,norm_mul,phase_norm,one_mul]
  exact mark_error hs F.hm F.hb n t h x z i j

def fieldEntry (n : ℕ) (σ e : ℝ) (x y : V) (i j : Fin 4) :=
  ∑' w : NormalReciprocalLattice b, dressed F G offset n σ e x ((w:V)+(y-x)) i j

include hs in
theorem field_budget (n : ℕ) (e : ℝ) (x y : V) (i j : Fin 4) :
    HasSum (fun w : NormalReciprocalLattice b => dressed F G offset n σ e x ((w:V)+(y-x)) i j)
      (fieldEntry b F G offset n σ e x y i j) ∧
    ‖fieldEntry b F G offset n σ e x y i j‖ ≤ F.M^n * UV.BoundedHop.cost b hs n := by
  obtain ⟨hsu,hb⟩ := (uniform_lift_sum b (wider hs)).choose_spec.2 (y-x)
  have hn := F.hm
  have hc := lift_cost_pos σ n
  have hg := hsu.mul_left (F.M^n * liftCost σ n)
  have h := hg.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun w : NormalReciprocalLattice b => dressed_bound hs F G offset n e x ((w:V)+(y-x)) i j)
  refine ⟨h.of_norm.hasSum, (norm_tsum_le_tsum_norm h).trans ?_⟩
  apply (h.tsum_le_tsum (fun w : NormalReciprocalLattice b => dressed_bound hs F G offset n e x ((w:V)+(y-x)) i j) hg).trans
  rw [tsum_mul_left,UV.BoundedHop.cost,← mul_assoc (F.M^n) (liftCost σ n) (liftSum b hs)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

include hs in
theorem field_error (n : ℕ) (e h : ℝ) (x y : V) (i j : Fin 4) :
    ‖fieldEntry b F G offset n σ (e+h) x y i j - fieldEntry b F G offset n σ e x y i j -
      h • fieldEntry b F G offset (n+1) σ e x y i j‖ ≤
      (3 * F.M^(n+2) * UV.BoundedHop.cost b hs (n+2)) * ‖h‖^2 := by
  obtain ⟨hsu,hb⟩ := (uniform_lift_sum b (wider hs)).choose_spec.2 (y-x)
  let f := fun n e (w : NormalReciprocalLattice b) => dressed F G offset n σ e x ((w:V)+(y-x)) i j
  let g := fun w => f n (e+h) w - f n e w - h • f (n+1) e w
  have H := (((field_budget b hs F G offset n (e+h) x y i j).1.sub
    (field_budget b hs F G offset n e x y i j).1).sub
    ((field_budget b hs F G offset (n+1) e x y i j).1.const_smul h))
  have up := (hsu.mul_left (F.M^(n+2) * liftCost σ (n+2))).mul_left (3*‖h‖^2)
  have hn := F.hm
  have hc := lift_cost_pos σ (n+2)
  rw [← H.tsum_eq]
  change ‖∑' w, g w‖ ≤ _
  refine (norm_tsum_le_tsum_norm H.summable.norm).trans ((H.summable.norm.tsum_le_tsum
    (fun w : NormalReciprocalLattice b => dressed_error hs F G offset n e h x ((w:V)+(y-x)) i j) up).trans ?_)
  rw [tsum_mul_left,tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ F.M^(n+2) * liftCost σ (n+2) by positivity))
      (show 0 ≤ 3*‖h‖^2 by positivity)).trans_eq
  unfold UV.BoundedHop.cost liftSum
  ring

theorem dressed_continuous (n : ℕ) (σ t : ℝ) (i j : Fin 4) :
    Continuous (fun p : V × V => dressed F G offset n σ t p.1 p.2 i j) :=
  (chord_continuous offset G.ha).mul (mark_continuous F n σ t i j)

include hs in
theorem field_measurable (n : ℕ) (e : ℝ) (i j : Fin 4) :
    Measurable (fun p : V × V => fieldEntry b F G offset n σ e p.1 p.2 i j) := by
  let f := fun (w : NormalReciprocalLattice b) (p : V × V) =>
    dressed F G offset n σ e p.1 ((w:V)+(p.2-p.1)) i j
  have hm (w) : Continuous (f w) := by
    have hv : Continuous (fun p : V × V => (w:V)+(p.2-p.1)) := by fun_prop
    let g := fun p : V × V => (p.1,(w:V)+(p.2-p.1))
    have hg : Continuous g := continuous_fst.prodMk hv
    change Continuous ((fun p : V × V => dressed F G offset n σ e p.1 p.2 i j) ∘ g)
    exact Continuous.comp (dressed_continuous F G offset n σ e i j) hg
  refine measurable_of_tendsto_metrizable'
    (f:=fun s : Finset (NormalReciprocalLattice b) => fun p => ∑ w ∈ s, f w p) atTop ?_ ?_
  · exact fun s => Finset.measurable_sum s fun w _ => (hm w).measurable
  · exact tendsto_pi_nhds.mpr fun p => (field_budget b hs F G offset n e p.1 p.2 i j).1

def fieldKernel (n : ℕ) (e : ℝ) : SlabKernel.Bounded SpinPoint where
  val x y := fieldEntry b F G offset n σ e x.1 y.1 x.2 y.2
  measurable := by
    let f := fun p : (V × V) × (Fin 4 × Fin 4) => fieldEntry b F G offset n σ e p.1.1 p.1.2 p.2.1 p.2.2
    have h : Measurable f := measurable_from_prod_countable_left (f := f) (fun ij =>
      field_measurable b hs F G offset n e ij.1 ij.2)
    let g := fun p : SpinPoint × SpinPoint => ((p.1.1,p.2.1),(p.1.2,p.2.2))
    have hg : Measurable g := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
    exact Measurable.comp (g := f) (f := g) h hg
  bound := F.M^n * UV.BoundedHop.cost b hs n
  nonneg := mul_nonneg (pow_nonneg F.hm _) (UV.BoundedHop.cost_nonneg b hs n)
  bounded x y := (field_budget b hs F G offset n e x.1 y.1 x.2 y.2).2

end UV.PhysicalShift