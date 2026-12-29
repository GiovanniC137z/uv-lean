import UV.HeatLinkVariationSum

/-! The marks in a fixed smooth real background differentiate the original Hilbert–Schmidt table, including its spin indices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {hr : 0 < R} {b : Frame}
variable (F B : Connection b) (e : ℝ) (ha : 0 < a)
include ha in
theorem jet_measurable (n : ℕ) (q : ℝ) (i j : Fin 4) :
    Measurable (fun p : V × V => jet F B e n a q p.1 p.2 i j) := by
  let f := fun (w : Net b) (p : V × V) =>
    term F B e n a q p.1 ((w:V)+(p.2-p.1)) i j
  have hf (w : Net b) : Continuous (f w) := by
    have g : Continuous (fun p : V × V => (p.1,(w:V)+(p.2-p.1))) := by fun_prop
    let u := fun p : V × V => (p.1,(w:V)+(p.2-p.1))
    let p := fun y : V × V => chordPhase e F.A y.1 y.2
    let v := fun y : V × V => marked n a q B.A y.1 y.2 i j
    change Continuous (fun y => (p ∘ u) y * (v ∘ u) y)
    exact Continuous.mul (Continuous.comp (f:=u) (g:=p) (chord_continuous e F.ha) g)
      (Continuous.comp (f:=u) (g:=v) (mark_continuous B.toField n a q i j) g)
  refine measurable_of_tendsto_metrizable'
    (f:=fun s : Finset (Net b) => fun p => ∑ w ∈ s, f w p) atTop ?_ ?_
  · exact fun s => Finset.measurable_sum s fun w _ => (hf w).measurable
  · exact tendsto_pi_nhds.mpr fun p => (jet_budget F B e ha n q p.1 p.2 i j).1

def spinJet (n : ℕ) (q : ℝ) : SlabKernel.Bounded SpinPoint where
  val x y := jet F B e n a q x.1 y.1 x.2 y.2
  measurable := by
    let f := fun p : (V × V) × (Fin 4 × Fin 4) => jet F B e n a q p.1.1 p.1.2 p.2.1 p.2.2
    have h : Measurable f := measurable_from_prod_countable_left (f := f) fun ij =>
      jet_measurable F B e ha n q ij.1 ij.2
    let g := fun p : SpinPoint × SpinPoint => ((p.1.1,p.2.1),(p.1.2,p.2.2))
    exact Measurable.comp (g := f) (f := g) h ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd))
  bound := B.M^n * UV.BoundedHop.cost b ha n
  nonneg := mul_nonneg (pow_nonneg B.hm _) (UV.BoundedHop.cost_nonneg b ha n)
  bounded x y := (jet_budget F B e ha n q x.1 y.1 x.2 y.2).2

open UV.WilsonCharge
variable {I : Type} [Countable I] (d : HilbertBasis I ℂ (SpinSpace b)) (m : ℝ)

def entries (n : ℕ) (q : ℝ) : TraceKernel I :=
  (0,(m:ℂ)⁻¹ • table (spinVolume b) d (spinJet F B e ha n q))

theorem mark_derivative (n : ℕ) (q : ℝ) :
    HasDerivAt (entries F B e ha d m n) (entries F B e ha d m (n+1) q) q := by
  have ht := differentiate (table (spinVolume b) d) ((spinVolume b).real univ)
    (fun K => table_bound (spinVolume b) d K)
    (table_difference (spinVolume b) d) (spinJet F B e ha n) (spinJet F B e ha (n+1) q) q
    (3 * B.M^(n+2) * UV.BoundedHop.cost b ha (n+2))
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg B.hm _)) (UV.BoundedHop.cost_nonneg ..))
    (fun h x y => jet_error F B e ha n q h x.1 y.1 x.2 y.2)
  exact (hasDerivAt_const q (0:ℂ)).prodMk (ht.const_smul (m:ℂ)⁻¹)

omit [Countable I] in
theorem original (t : ℝ) :
    entries F B e ha d m 0 (e*t) = jetTable b ha (shift F B t).toField d m 0 e := by
  let K := spinJet F B e ha 0 (e*t)
  let J := UV.BoundedHop.kernel b ha (shift F B t).toField 0 e
  have h (x y : SpinPoint) : K.val x y = J.val x y := jet_zero F B e t x.1 y.1 x.2 y.2
  have u := table_difference (spinVolume b) d K J J J (-1)
    (fun x y => by rw [h,sub_self,neg_one_smul,zero_sub,neg_neg])
  rw [sub_self,neg_one_smul,zero_sub,neg_neg] at u
  unfold entries jetTable
  unfold K J at u
  rw [u]


end UV.HeatBulk.Variation
