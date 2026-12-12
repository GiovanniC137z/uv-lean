import UV.WilsonSmoothVertices

/-! Charged Fourier labels of the connected logarithm, with the two pieces
of its single visit and the signed cyclic factors of all longer words. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open private UV.WilsonCharge.pathForm_budget from UV.WilsonChargeMarkedCycles

def readOn (L : Law) (f : (y : PreparedSample) → Good L y → ℂ) (y : PreparedSample) :=
  if a : Good L y then f y a else 0

private theorem crossed_mass (u v : HSKernel Slot) :
    let f := fun i : Slot × Slot => matrixEntry u i.1 i.2 * matrixEntry v i.2 i.1
    Summable (fun i => ‖f i‖) ∧ (∑' i, ‖f i‖) ≤ ‖u‖*‖u‖ + ‖v‖*‖v‖ ∧
      HasSum f (crossedTrace (matrixEntry u) (matrixEntry v)) := by
  intro f
  have s := crossed_trace_summable (matrix_entry_square u) (matrix_entry_square v)
  refine ⟨s.norm,?_,s.hasSum⟩
  have eq (b : HSKernel Slot) : (∑' i : Slot × Slot, ‖matrixEntry b i.1 i.2‖^2) = ‖b‖*‖b‖ := by
    simpa [matrixEntry,pow_two] using (lp.norm_rpow_eq_tsum (p:=2) (by norm_num) b).symm
  have h := (matrix_entry_square u).add (matrix_entry_square v).prod_symm
  apply (s.norm.tsum_le_tsum _ h).trans_eq
  · rw [Summable.tsum_add (matrix_entry_square u) (matrix_entry_square v).prod_symm,
      eq,←eq v]
    exact congrArg (‖u‖*‖u‖ + ·) ((Equiv.prodComm Slot Slot).tsum_eq (fun p => ‖matrixEntry v p.1 p.2‖^2))
  · intro i
    simp only [Prod.fst_swap,Prod.snd_swap,norm_mul]
    nlinarith [sq_nonneg (‖matrixEntry u i.1 i.2‖ - ‖matrixEntry v i.2 i.1‖)]

def crossed (m w : ℝ) (p : ℕ) : Series :=
  { idx := Slot × Slot, route := fun i =>
    (Poly.coeff (freeSection m w i.1 i.2)).mul (vertex m w i.2 i.1 p) }

variable (L : Law) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
theorem crossed_sound (p : ℕ) : Series.sound L (crossed m w p)
    (readOn L fun y a => crossedTrace (matrixEntry (A L m w y a)) (matrixEntry (D hm hw L y a p))) := by
  obtain ⟨b,bm,hb⟩ := A_cap L m w
  obtain ⟨c,cm,hc⟩ := D_cap L hm hw p
  refine ⟨fun i => (Poly.regular.coeff (freeSection_bounded hw m i.1 i.2)).mul
    (vertex_regular hm hw _ _ _),_,(bm.mul bm).add (cm.mul cm),?_⟩
  filter_upwards [good L] with y a
  simp only [crossed,Series.term,Poly.mul_read,Poly.coeff_read,freeSection_read L m w _ _ y a,
    vertex_read L hm hw _ _ p y a,readOn,dif_pos a]
  obtain ⟨s,t,u⟩ := crossed_mass (A L m w y a) (D hm hw L y a p)
  exact ⟨s,t.trans (add_le_add (mul_self_le_mul_self (norm_nonneg _) (hb y a))
    (mul_self_le_mul_self (norm_nonneg _) (hc y a))),u⟩

def loop (m w : ℝ) {n : ℕ} (p : Fin (n+2)→ℕ) : Series :=
  { idx := Fin (n+2)→Slot, route := fun i =>
    Poly.product (fun j => vertex m w (i j) (i (j+1)) (p j)) }

theorem loop_sound {n : ℕ} (p : Fin (n+2)→ℕ) : Series.sound L (loop m w p)
    (readOn L fun y a => mixedVisitTrace Slot n (fun j => D hm hw L y a (p j))) := by
  choose b bm hb using fun j => D_cap L hm hw (p j)
  refine ⟨fun _ => Poly.regular.product (fun _ => vertex_regular hm hw _ _ _),_,Moments.prod bm,?_⟩
  filter_upwards [good L] with y a
  simp only [loop,Series.term,Poly.product_read,vertex_read L hm hw _ _ _ y a,readOn,dif_pos a]
  have e := UV.WilsonCharge.pathForm_budget (n:=n) (fun j => D hm hw L y a (p j))
  exact ⟨e.1,e.2.trans (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j y a)),e.1.of_norm.hasSum⟩

def cycle (m w : ℝ) : (n : ℕ) → (Fin n→ℕ) → Series
  | 0,_ => Series.constant 0
  | 1,_ => Series.constant 0
  | n+2,p => (Series.constant (-(-1:ℂ)^(n+2)/((n:ℂ)+2))).mul (loop m w p)

theorem cycle_sound (n : ℕ) (p : Fin n→ℕ) : Series.sound L (cycle m w n p)
    (readOn L fun y a => cycleSeries Slot n (fun j => D hm hw L y a (p j))) := by
  match n with
  | 0 | 1 =>
    apply (Series.sound.const L 0).congr
    filter_upwards [good L] with y a
    rw [readOn,dif_pos a]
    rfl
  | n+2 =>
    apply ((Series.sound.const L (-(-1:ℂ)^(n+2)/((n:ℂ)+2))).mul (loop_sound L hm hw p)).congr
    filter_upwards [good L] with y a
    simp only [readOn,dif_pos a,Pi.mul_apply,cycleSeries,ContinuousMultilinearMap.smul_apply,smul_eq_mul]

def connected (m w : ℝ) (p : ℕ) :=
  ((Series.single (leading m w p)).add ((Series.constant (-1)).mul (crossed m w p))).add
    (Series.total fun c : OrderedFinpartition p => Series.total fun σ : Equiv.Perm (Fin c.length) =>
      cycle m w c.length (fun j => c.partSize (σ j)))

theorem connected_sound (p : ℕ) : Series.sound L (connected m w p)
    (readOn L fun y a => connectedElectricJet hm hw (h y) (lo y) (meas L y) a p) := by
  have cyc := Series.sound.total fun c : OrderedFinpartition p =>
    Series.sound.total fun σ : Equiv.Perm (Fin c.length) =>
      cycle_sound L hm hw c.length (fun j => c.partSize (σ j))
  apply (((leading_sound L m w p).add ((Series.sound.const L (-1)).mul
    (crossed_sound L hm hw p))).add cyc).congr
  filter_upwards [good L] with y a
  simp only [readOn,dif_pos a,Pi.mul_apply,Pi.add_apply,neg_one_mul,←sub_eq_add_neg,
    leading_read,connectedElectricJet]

end UV.WilsonCharge.Bare
