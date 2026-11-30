import UV.ThermalPairGraphMagnetic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import UV.ContinueOSPositiveWick
import UV.ContinueMomentumRoutingConclusion

/-! Gaussian contractions and full-lattice edge assignments for real
standing-mode source profiles of the free thermal magnetic comparison. -/
noncomputable section
namespace UV.ThermalPair.Graph
open Classical Real MeasureTheory UV.SectorPlane
open scoped ENNReal RealInnerProductSpace

/-- A bounded real profile on all the frequencies and spatial momenta
of one magnetic polarization. -/
structure Probe where
  val : Transfer→ℝ
  cap : ℝ
  bound : ∀ q, |val q|≤cap

/-- Real Hilbert-space representative for the magnetic covariance. -/
def modeVector {t d r : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) (w : Probe) :
    lp (fun _ : Transfer => ℝ) 2 :=
  ⟨fun q => sqrt (magneticLine t d r q)*w.val q,by
    apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
    norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,mul_pow]
    simp_rw [sq_sqrt (magnetic_nonneg _ _ _ _)]
    apply ((magnetic_summable ht hd hr).mul_right (w.cap^2)).of_nonneg_of_le
      (fun q => mul_nonneg (magnetic_nonneg ..) (sq_nonneg _))
    intro q
    apply mul_le_mul_of_nonneg_left _ (magnetic_nonneg ..)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (w.bound q) 2⟩

def sourceEntry (t d r : ℝ) (u v : Probe) (q : Transfer) :=
  magneticLine t d r q*u.val q*v.val q

private theorem source_abs {t d r : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) (u v : Probe) :
    Summable (fun q => ‖sourceEntry t d r u v q‖) := by
  apply ((magnetic_summable ht hd hr).mul_right (u.cap*v.cap)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro q
  simp only [sourceEntry,Real.norm_eq_abs,abs_mul,abs_of_nonneg (magnetic_nonneg t d r q),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (u.bound q) (v.bound q) (abs_nonneg _) ((abs_nonneg _).trans (u.bound q))) (magnetic_nonneg ..)

theorem mode_inner {t d r : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) (u v : Probe) :
    ⟪modeVector ht hd hr u,modeVector ht hd hr v⟫=∑' q,sourceEntry t d r u v q := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro q
  change (_*v.val q)*(_*u.val q)=_
  calc _ = (sqrt (magneticLine t d r q))^2*u.val q*v.val q := by ring
       _ = _ := by rw [sq_sqrt (magnetic_nonneg ..)]; rfl

/-- Every labelled photon pair carries its own independent full-lattice
momentum, including when two pairs join the same source slots. -/
def pairingRows {p : ℕ} (t d r : ℝ) (h : Fin p→Probe) (P : List (Fin p × Fin p))
    (z : Fin P.length → Transfer) :=
  ∏ j,sourceEntry t d r (h (P.get j).1) (h (P.get j).2) (z j)

theorem pairing_countable_assignment {p : ℕ} {t d r : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r)
    (h : Fin p→Probe) (P : List (Fin p × Fin p)) :
    Summable (fun z => ‖pairingRows t d r h P z‖) ∧
      CurvatureWick.matchingWeight (fun i j => ∑' q,sourceEntry t d r (h i) (h j) q) P =
        ∑' z,pairingRows t d r h P z := by
  let f := fun (e : Fin P.length) => sourceEntry t d r (h (P.get e).1) (h (P.get e).2)
  have ints (e) : Integrable (f e) Measure.count := integrable_count_iff.mpr (source_abs ht hd hr _ _)
  have pc : Measure.pi (fun _ : Fin P.length => (Measure.count : Measure Transfer))=Measure.count := by
    apply Measure.ext_of_singleton
    intro n
    rw [←Set.univ_pi_singleton n,Measure.pi_pi,Set.univ_pi_singleton]; simp
  have joint := Integrable.fintype_prod ints
  rw [pc] at joint
  refine ⟨integrable_count_iff.mp joint,?_⟩
  have L : CurvatureWick.matchingWeight (fun i j => ∑' q,sourceEntry t d r (h i) (h j) q) P =
      ∏ e,∑' q,f e q := by
    unfold CurvatureWick.matchingWeight
    conv_lhs => rw [←List.ofFn_get P,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [L]
  calc _ = ∏ e, ∫ x,f e x ∂Measure.count := by
           apply Finset.prod_congr rfl
           intro e _
           simpa [Measure.real] using (integral_countable' (ints e)).symm
       _ = ∫ z, pairingRows t d r h P z ∂Measure.count := by
           rw [←pc]; exact (integral_fintype_prod_eq_prod f).symm
       _ = _ := by simpa [Measure.real] using integral_countable' joint

/-- A single Gaussian probability law realizes every finite moment of
bounded real magnetic sources. Each positional pairing equals an
absolutely convergent sum with an independent mode for every edge. -/
theorem magnetic_source_wick {t d r : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) :
    ∃ μ : Measure (Probe→ℝ), IsProbabilityMeasure μ ∧ ∀ (p : ℕ) (h : Fin p→Probe),
      Integrable (fun z => ∏ i,z (h i)) μ ∧
      (∫ z, ∏ i,z (h i) ∂μ)=((wilsonWickPartnerLists p).map
        (fun P => ∑' a,pairingRows t d r h P a)).sum := by
  let Q : OSPositiveCovariance Probe :=
    { entry := fun u v => ⟪modeVector ht hd hr u,modeVector ht hd hr v⟫
      pos := fun s => Matrix.posSemidef_gram ℝ (fun i => modeVector ht hd hr (s i)) }
  letI : Inhabited Probe := ⟨⟨fun _ => 0,0,by simp⟩⟩
  obtain ⟨μ,limit,_⟩ := osPositiveGaussianProcess Q
  have W := osPositiveProcess_wick Q μ limit
  haveI (J : Finset Probe) : IsProbabilityMeasure (Q.family J) :=
    @OSPositiveCovariance.law_probability _ Q J _ (Classical.decEq _) Subtype.val
  refine ⟨μ,limit.isProbabilityMeasure,?_⟩
  intro p h
  have H := W.moment p (List.ofFn h) (by rw [List.length_ofFn]; omega)
  have I := W.integrable (List.ofFn h)
  have mon : osMonomial (fun (i : Probe) (z : Probe→ℝ) => z i) (List.ofFn h) = fun z => ∏ i,z (h i) := by
    funext z
    simp [osMonomial,Function.comp_def,List.prod_ofFn]
  rw [mon] at H I
  refine ⟨I,H.trans ((wilson_labelled_wick_expansion p Q.entry h).trans ?_)⟩
  congr 1
  apply List.map_congr_left
  intro P _
  have eq : Q.entry = fun u v => ∑' q,sourceEntry t d r u v q :=
    funext₂ (mode_inner ht hd hr)
  rw [eq]
  exact (pairing_countable_assignment ht hd hr h P).2

/-- Construct all charged translations from the actual ordered endpoints
of the contracted photon edges, the conserved tree chart, and the
external marked transfers. The reverse orientation also reverses the
fermionic half-integer frequency. -/
def markedCycles {V E : Type*} [Fintype V] [Fintype E] (G : MomentumNetwork V E)
    {N : V→ℕ} (M : MomentumMarks G (fun v => N v+2)) (T : Finset E)
    (x : (v : V)→Fin (N v+2)→Transfer) (rev : (v : V)→Fin (N v+2)→Bool)
    (c : MomentumNetwork.Chords T→Transfer) (v : V) : Cycle (N v) :=
  let q := G.route T (fun w => ∑ i,x w i) c
  let mark := fun (i : Fin (N v+2)) =>
    let shift := M.translation G q x v i.castSucc
    if rev v i then Relabel.signed (-shift) true else Relabel.signed shift false
  { first := mark 0
    second := mark 1
    more := fun j => mark ⟨j.val+2,by omega⟩ }

/-- A connected labelled Gaussian contraction of the photon slots has an
exact conserved routing. Every charged cycle returns to its initial
momentum and the entire frequency/spatial graph is absolutely summable.
Unpaired external slots enter as fixed conserved momentum injections. -/
theorem connected_wick_graph {V : Type*} [Fintype V] {N : V→ℕ} {p : ℕ}
    (loc : Fin p→(v : V) × Fin (N v+2)) (j : Fin (wilsonWickPartnerLists p).length)
    (root : V) (x : (v : V)→Fin (N v+2)→Transfer) (sumZero : ∑ v, ∑ i,x v i=0)
    (rev : (v : V)→Fin (N v+2)→Bool)
    (connected : (momentumWickNetwork loc j).Connected Finset.univ)
    {t d r u m : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    let G := momentumWickNetwork loc j
    let M := momentumWickMarks loc j
    let b := fun v => ∑ i,x v i
    ∃ T, G.IsSpanningTree T ∧
      Nonempty ((MomentumNetwork.Chords T→Transfer) ≃ {q // G.boundary Finset.univ q=b}) ∧
      (∀ c v a, a+M.translation G (G.route T b c) x v (Fin.last (N v+2)) =
                a+M.translation G (G.route T b c) x v 0) ∧
      Summable (fun z => ‖amplitude G T b (markedCycles G M T x rev) t d r u m z‖) := by
  classical
  intro G M b
  obtain ⟨T,_,hT⟩ := G.spanning_tree connected
  exact ⟨T,hT,⟨G.routingEquiv hT root b sumZero⟩,
    fun c v a => M.routed_return G hT root x sumZero c v a,
    (absolute G T b (markedCycles G M T x rev) ht hd hr hu hm).1⟩

end UV.ThermalPair.Graph
