import UV.ThermalPairGraphLines
import UV.ContinueMomentumRoutingChart

/-! Simultaneous summation of finite bare thermal pair-model contractions
on a fixed selected plane. Each contracted charged cycle has two distinct
marked propagators and any further finite number of propagators. -/
noncomputable section
namespace UV.ThermalPair.Graph
open Classical Real MeasureTheory UV.SectorPlane

/-- Relabel a charged line by its routed integer momenta. Bijections
include all integral shifts and either choice of loop orientation. -/
structure Relabel where
  time : ℤ ≃ ℤ
  space : OrderedHopWinding ≃ OrderedHopWinding

def Relabel.apply (R : Relabel) (x : Transfer) : Transfer := (R.time x.1,R.space x.2)

/-- The reverse of a half-integer energy labelled n is labelled −n−1. -/
def Relabel.signed (offset : Transfer) (reverse : Bool) : Relabel where
  time := if reverse then (Equiv.neg _).trans (Equiv.addRight (offset.1-1)) else Equiv.addRight offset.1
  space := if reverse then (Equiv.neg _).trans (Equiv.addRight offset.2) else Equiv.addRight offset.2

theorem Relabel.reversed_frequency (t : ℝ) (offset : Transfer) (n : ℤ) :
    fermionFrequency t ((Relabel.signed offset true).time n)=
      -fermionFrequency t n+t*(offset.1:ℝ) := by
  change t*((((-n+(offset.1-1):ℤ):ℝ))+1/2)=_
  unfold fermionFrequency
  push_cast
  ring

structure Cycle (N : ℕ) where
  first : Relabel
  second : Relabel
  more : Fin N → Relabel

def Cycle.word {N : ℕ} (L : Cycle N) (t d u m : ℝ) (x : Transfer) : ℂ :=
  chargedLine t d u m (L.first.apply x)*chargedLine t d u m (L.second.apply x)*
    ∏ j, chargedLine t d u m ((L.more j).apply x)

def cycleCost (N : ℕ) (t d u m : ℝ) :=
  m⁻¹^N*(∑' p,heat d u p)*(∑' n,(freqBound m t n)^2)

set_option maxHeartbeats 500000 in
private theorem paired_freq {m t : ℝ} (ht : 0<t) (A B : ℤ ≃ ℤ) :
    let f := fun n => freqBound m t (A n)*freqBound m t (B n)
    Summable f ∧ (∑' n,f n) ≤ ∑' n,(freqBound m t n)^2 := by
  intro f
  let g := fun n => (freqBound m t n)^2
  have S := frequency_square_summable (m := m) ht
  have Sa : Summable (fun n => g (A n)) := A.summable_iff.mpr S
  have Sb : Summable (fun n => g (B n)) := B.summable_iff.mpr S
  have maj := (Sa.add Sb).div_const 2
  have le (n) : f n ≤ (g (A n)+g (B n))/2 := by dsimp [f,g]; nlinarith only [sq_nonneg (freqBound m t (A n)-freqBound m t (B n))]
  have sf := maj.of_nonneg_of_le (fun n => mul_nonneg (freq_nonneg _ _ _) (freq_nonneg _ _ _)) le
  refine ⟨sf,(sf.tsum_le_tsum le maj).trans_eq ?_⟩
  rw [tsum_div_const,Sa.tsum_add Sb,A.tsum_eq g,B.tsum_eq g]
  ring

set_option maxHeartbeats 700000 in
/-- Bound the charged circulation before summing the photon transfers.
The cost depends on the number of lines and the physical scales, and is
uniform in every routed shift and simultaneous hard transfer. -/
theorem cycle_absolute {N : ℕ} (L : Cycle N) {t d u m : ℝ}
    (ht : 0<t) (hd : 0<d) (hu : 0<u) (hm : 0<m) :
    Summable (fun x => ‖L.word t d u m x‖) ∧
      (∑' x, ‖L.word t d u m x‖) ≤ cycleCost N t d u m := by
  let f := fun n => freqBound m t (L.first.time n)*freqBound m t (L.second.time n)
  let h := fun p => heat d u (L.first.space p)
  have sf := paired_freq (m := m) ht L.first.time L.second.time
  have sh : Summable h := L.first.space.summable_iff.mpr (heat_summable hd hu)
  have fp : 0≤f := fun _ => mul_nonneg (freq_nonneg _ _ _) (freq_nonneg _ _ _)
  have hp : 0≤h := fun _ => (exp_pos _).le
  have joint : Summable (fun x : Transfer => f x.1*h x.2) := sf.1.mul_of_nonneg sh fp hp
  have maj := joint.mul_left (m⁻¹^N)
  have le (x : Transfer) : ‖L.word t d u m x‖ ≤ m⁻¹^N*(f x.1*h x.2) := by
    rw [Cycle.word,norm_mul,norm_mul,norm_prod]
    have one (R : Relabel) := charged_bound hm hu.le t d (R.apply x)
    have freq (R : Relabel) : ‖chargedLine t d u m (R.apply x)‖≤freqBound m t (R.time x.1) :=
      (one R).1.trans (mul_le_of_le_one_left (freq_nonneg ..) (one R).2.1)
    have rest : (∏ j, ‖chargedLine t d u m ((L.more j).apply x)‖) ≤ m⁻¹^N := by
      apply (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => (freq (L.more j)).trans (one (L.more j)).2.2)).trans_eq
      simp
    calc _ ≤ (heat d u (L.first.space x.2)*freqBound m t (L.first.time x.1)*
          freqBound m t (L.second.time x.1))*m⁻¹^N :=
        mul_le_mul (mul_le_mul (one L.first).1 (freq L.second) (norm_nonneg _) (mul_nonneg (exp_pos _).le (freq_nonneg ..))) rest
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by exact mul_nonneg (mul_nonneg (exp_pos _).le (freq_nonneg ..)) (freq_nonneg ..))
         _ = _ := by dsimp [h,f]; ring
  have sw := maj.of_nonneg_of_le (fun _ => norm_nonneg _) le
  refine ⟨sw,(sw.tsum_le_tsum le maj).trans ?_⟩
  rw [tsum_mul_left,joint.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right,show (∑' p,h p)=(∑' p,heat d u p) from L.first.space.tsum_eq (heat d u)]
  unfold cycleCost
  have pos : 0 ≤ ∑' p,heat d u p := tsum_nonneg (fun _ => (exp_pos _).le)
  calc _ ≤ m⁻¹^N*((∑' n,(freqBound m t n)^2)*(∑' p,heat d u p)) :=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sf.2 pos) (pow_nonneg (inv_nonneg.mpr hm.le) _)
       _ = _ := by ring

theorem sum_independent {V X : Type*} [Fintype V] [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : V→X→ℝ)
    (p : ∀ v x, 0≤f v x) (h : ∀ v, Summable (f v)) :
    (∑' z : V→X, ∏ v,f v (z v)) = ∏ v, ∑' x,f v x := by
  classical
  have hs (v : V) : Integrable (f v) Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_of_nonneg (p v _)] using h v)
  have piCount : Measure.pi (fun _ : V => (Measure.count : Measure X))=Measure.count := by
    apply Measure.ext_of_singleton
    intro n
    rw [←Set.univ_pi_singleton n,Measure.pi_pi,Set.univ_pi_singleton]; simp
  have joint := Integrable.fintype_prod hs
  rw [piCount] at joint
  calc _ = ∫ z : V→X, (∏ v,f v (z v)) ∂Measure.count := by
           simpa [Measure.real] using (integral_countable' joint).symm
       _ = _ := by
         rw [←piCount,integral_fintype_prod_eq_prod]
         apply Finset.prod_congr rfl
         intro v _
         simpa [Measure.real] using integral_countable' (hs v)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A labelled contraction summed over its independent photon chords and
one full frequency/spatial circulation per fermion cycle. -/
def amplitude (G : MomentumNetwork V E) (T : Finset E) (b : V→Transfer) {N : V→ℕ}
    (L : (MomentumNetwork.Chords T→Transfer)→(v : V)→Cycle (N v))
    (t d r u m : ℝ) (z : (MomentumNetwork.Chords T→Transfer) × (V→Transfer)) : ℂ :=
  ((∏ e : (↥T), magneticLine t d r (G.route T b z.1 e.val))*
    (∏ j : MomentumNetwork.Chords T, magneticLine t d r (z.1 j)):ℝ)*
    ∏ v,(L z.1 v).word t d u m (z.2 v)

set_option maxHeartbeats 800000 in
/-- At fixed positive frequency and spatial spacings, mass and depths,
the absolute sum over *all* loop momenta exists. The cost is independent
of all external transfers and all affine relabellings of the charged
cycles. The graph may have self-edges or multiple edges. -/
theorem absolute (G : MomentumNetwork V E) (T : Finset E) (b : V→Transfer) {N : V→ℕ}
    (L : (MomentumNetwork.Chords T→Transfer)→(v : V)→Cycle (N v))
    {t d r u m : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    let F := amplitude G T b L t d r u m
    Summable (fun z => ‖F z‖) ∧
      (∑' z,‖F z‖) ≤ (∑' q,magneticLine t d r q)^Fintype.card (MomentumNetwork.Chords T)*
        ∏ v,cycleCost (N v) t d u m := by
  classical
  intro F
  let W := fun q : MomentumNetwork.Chords T→Transfer => ∏ j, magneticLine t d r (q j)
  let B := fun q : MomentumNetwork.Chords T→Transfer => ∏ e : (↥T), magneticLine t d r (G.route T b q e.val)
  let A := fun q (v : V) (x : Transfer) => ‖(L q v).word t d u m x‖
  let cost := ∏ v,cycleCost (N v) t d u m
  have costpos v : 0≤cycleCost (N v) t d u m := by
    exact (tsum_nonneg (fun _ => norm_nonneg _)).trans (cycle_absolute (L 0 v) ht hd hu hm).2
  have wpos (q) : 0≤W q := Finset.prod_nonneg (fun _ _ => magnetic_nonneg ..)
  have bpos (q) : 0≤B q := Finset.prod_nonneg (fun _ _ => magnetic_nonneg ..)
  have ble (q) : B q≤1 := Finset.prod_le_one (fun _ _ => magnetic_nonneg ..) (fun _ _ => magnetic_le_one hr.le ..)
  have weights (v : MomentumNetwork.Chords T) : Summable (magneticLine t d r) := magnetic_summable ht hd hr
  have hw : Summable W := wilson_summable_product (fun _ _ => magnetic_nonneg ..) weights
  have normF (q z) : ‖F (q,z)‖=(B q*W q)*∏ v,A q v (z v) := by
    change ‖((B q*W q:ℝ):ℂ)*_‖=_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bpos q) (wpos q)),norm_prod]
  have fiber (q) : Summable (fun x => ‖F (q,x)‖) ∧ (∑' x,‖F (q,x)‖)≤W q*cost := by
    simp_rw [normF]
    have comp (v : V) := cycle_absolute (L q v) ht hd hu hm
    have pos (v x) : 0≤A q v x := norm_nonneg _
    refine ⟨(wilson_summable_product pos (fun v => (comp v).1)).mul_left _,?_⟩
    rw [tsum_mul_left,sum_independent (A q) pos (fun v => (comp v).1)]
    exact mul_le_mul (mul_le_of_le_one_left (wpos q) (ble q))
      (Finset.prod_le_prod (fun v _ => tsum_nonneg (pos v)) (fun v _ => (comp v).2))
      (Finset.prod_nonneg (fun v _ => tsum_nonneg (pos v))) (wpos q)
  have outer := (hw.mul_right cost).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun q => (fiber q).2)
  have full := (summable_prod_of_nonneg (fun z => norm_nonneg (F z))).mpr ⟨fun q => (fiber q).1,outer⟩
  refine ⟨full,?_⟩
  rw [full.tsum_prod]
  apply (outer.tsum_le_tsum (fun q => (fiber q).2) (hw.mul_right cost)).trans_eq
  rw [tsum_mul_right]
  congr 1
  simpa only [Finset.prod_const,Finset.card_univ] using sum_independent
    (fun _ : MomentumNetwork.Chords T => magneticLine t d r) (fun _ _ => magnetic_nonneg ..) weights

end UV.ThermalPair.Graph
