import UV.ThermalPairCircleCycle
import UV.ThermalPairCARPairFourier
import UV.ThermalPairGraph

/-! The directed, translated half-integer frequencies and spatial windings
in a finite charged cycle arise from the physical twisted CAR circle lines. -/
noncomputable section
namespace UV.ThermalPair.Graph
open Real MeasureTheory AddCircle UV.SectorPlane

structure ChargedRoute where
  offset : Transfer
  reverse : Bool
  spin : Fin 4

def ChargedRoute.relabel (l : ChargedRoute) := Relabel.signed l.offset l.reverse

private def circleShift (l : ChargedRoute) : ℤ := if l.reverse then l.offset.1-1 else l.offset.1

def ChargedRoute.circle {β : ℝ} [Fact (0<β)] (l : ChargedRoute) (d u m : ℝ)
    (p : OrderedHopWinding) (z : AddCircle β) : ℂ :=
  CARTrace.chargedCircle d u m (circleShift l) (l.spin,l.relabel.space p)
    (if l.reverse then z else -z)

theorem routed_circle_control {β : ℝ} [Fact (0<β)] (l : ChargedRoute) (d u m : ℝ)
    (p : OrderedHopWinding) : Measurable (l.circle (β:=β) d u m p) ∧
      ∀ z, ‖l.circle (β:=β) d u m p z‖ ≤ ‖heat d u (l.relabel.space p)‖ := by
  have h := CARTrace.charged_circle_control (β:=β) d u m (circleShift l) (l.spin,l.relabel.space p)
  let f := CARTrace.chargedCircle (β:=β) d u m (circleShift l) (l.spin,l.relabel.space p)
  change Measurable (fun z => f (if l.reverse then z else -z)) ∧
    ∀ z, ‖f (if l.reverse then z else -z)‖ ≤ _
  cases e : l.reverse
  · exact ⟨h.1.comp measurable_neg,fun z => h.2 (-z)⟩
  · exact h

theorem routed_circle_memLp {β : ℝ} [Fact (0<β)] (l : ChargedRoute) (d u m : ℝ) (p : OrderedHopWinding) :
    MemLp (l.circle (β := β) d u m p) 2 haarAddCircle := by
  let f := CARTrace.chargedCircle (β := β) d u m (circleShift l) (l.spin,l.relabel.space p)
  have hf : MemLp f 2 haarAddCircle  := CARTrace.charged_circle_memLp ..
  change MemLp (fun z : AddCircle β => f (if l.reverse then z else -z)) 2 haarAddCircle
  cases h : l.reverse
  · simpa only [Function.comp_def,Bool.false_eq_true,if_false] using
      hf.comp_measurePreserving (Measure.measurePreserving_neg haarAddCircle)
  · simpa only [if_true] using hf

private theorem neg_coeff {β : ℝ} [Fact (0<β)] (f : AddCircle β → ℂ) (n : ℤ) :
    fourierCoeff (fun z => f (-z)) n = fourierCoeff f (-n) := by
  unfold fourierCoeff
  rw [←integral_neg_eq_self (fun z => fourier (-(-n)) z • f z) haarAddCircle]
  simp only [fourier_apply,zsmul_neg,neg_neg,neg_zsmul]

/-- Exactly the manuscript's signed fermionic index, including the -1
in reversal of a half-odd-integer energy. -/
theorem routed_circle_fourier {β d m : ℝ} [Fact (0<β)] (hd : 0<d) (hm : 0<m)
    (u : ℝ) (l : ChargedRoute) (p : OrderedHopWinding) (n : ℤ) :
    fourierCoeff (l.circle (β := β) d u m p) n =
      (β : ℂ)⁻¹ * chargedLine (2*π/β) d u m (l.relabel.apply (n,p)) := by
  let f := CARTrace.chargedCircle (β := β) d u m (circleShift l) (l.spin,l.relabel.space p)
  change fourierCoeff (fun z => f (if l.reverse then z else -z)) n =
    (β : ℂ)⁻¹ * chargedLine (2*π/β) d u m (l.relabel.time n,l.relabel.space p)
  cases h : l.reverse
  · simp only [Bool.false_eq_true,if_false,neg_coeff,f,CARTrace.charged_circle_fourier hd hm]
    have t : circleShift l - -n = l.relabel.time n := by
      simp [circleShift,ChargedRoute.relabel,Relabel.signed,h,add_comm]
    rw [t]
  · simp only [if_true,f,CARTrace.charged_circle_fourier hd hm]
    have t : circleShift l - n = l.relabel.time n := by
      simp [circleShift,ChargedRoute.relabel,Relabel.signed,h,sub_eq_add_neg,add_comm]
      abel
    rw [t]

def routeCycle {N : ℕ} (a b : ChargedRoute) (v : Fin N → ChargedRoute) : Cycle N :=
  ⟨a.relabel,b.relabel,fun j => (v j).relabel⟩

/-- Rooted nested integrals over one normalized period for each intermediate
vertex, evaluated at coincident outer times to close the cycle. -/
def chargedCycleTime {β : ℝ} [Fact (0<β)] {N : ℕ} (a b : ChargedRoute) (v : Fin N → ChargedRoute)
    (d u m : ℝ) (p : OrderedHopWinding) : ℂ :=
  circleChain (β := β) (a.circle d u m p) (b.circle d u m p)
    (List.ofFn (fun i => (v i).circle d u m p)) 0

/-- Exact frequency representation of a closed charged cycle at each
spatial winding, for arbitrary signed routes and any length at least two. -/
theorem charged_cycle_fourier {β d m : ℝ} [Fact (0<β)] (hd : 0<d) (hm : 0<m)
    (u : ℝ) {N : ℕ} (a b : ChargedRoute) (v : Fin N → ChargedRoute) (p : OrderedHopWinding) :
    let L := routeCycle a b v
    let C (n : ℤ) := (β : ℂ)⁻¹^(N+2) * L.word (2*π/β) d u m (n,p)
    Summable (fun n => ‖C n‖) ∧ chargedCycleTime (β:=β) a b v d u m p = ∑' n,C n := by
  intro L C
  let F (l : ChargedRoute) := l.circle (β := β) d u m p
  let tail := List.ofFn (fun i => F (v i))
  have integr (k : AddCircle β → ℂ) (hk : k ∈ tail) : Integrable k haarAddCircle := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    exact (routed_circle_memLp (v i) d u m p).integrable (by norm_num)
  have eq := circle_chain_fourier (routed_circle_memLp (β := β) a d u m p)
    (routed_circle_memLp (β := β) b d u m p) tail integr
  have coeff (n : ℤ) : chainCoeff (F a) (F b) tail n = C n := by
    simp only [chainCoeff,tail,List.map_ofFn,List.prod_ofFn,Function.comp_apply,F,
      routed_circle_fourier hd hm,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,C,L,routeCycle,Cycle.word,pow_add,pow_two]
    ring
  change Summable (fun n => ‖chainCoeff (F a) (F b) tail n‖) ∧ _ at eq
  refine ⟨by simpa only [coeff] using eq.1,?_⟩
  have close := eq.2 0
  change chargedCycleTime (β := β) a b v d u m p = ∑' n, chainCoeff (F a) (F b) tail n * fourier n 0 at close
  simpa only [coeff,fourier_apply,zsmul_zero,toCircle_zero,Circle.coe_one,mul_one] using close

set_option maxHeartbeats 500000 in
/-- The spatial sum of the same rooted time integrals agrees with the
joint, absolutely convergent spatial and Matsubara graph sum. -/
theorem charged_cycle_spacetime {β d u m : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hu : 0<u) (hm : 0<m)
    {N : ℕ} (a b : ChargedRoute) (v : Fin N → ChargedRoute) :
    let L := routeCycle a b v
    let C (x : Transfer) := (β : ℂ)⁻¹^(N+2) * L.word (2*π/β) d u m x
    let T := chargedCycleTime (β := β) a b v d u m
    Summable (fun x => ‖C x‖) ∧ Summable (fun p => ‖T p‖) ∧
      (∑' p,T p) = ∑' x,C x := by
  intro L C T
  have ht : 0 < 2*π/β := div_pos (by positivity) hb.out
  have h := cycle_absolute L ht hd hu hm
  have joint : Summable (fun x => ‖C x‖) := by
    simp only [C,norm_mul]
    exact h.1.mul_left _
  let f (x : OrderedHopWinding × ℤ) := C x.swap
  have swapped : Summable (fun x => ‖f x‖) := (Equiv.prodComm _ _).summable_iff.mpr joint
  have eq (p) : T p = ∑' n, f (p,n) := (charged_cycle_fourier (β := β) hd hm u a b v p).2
  have prod := (summable_prod_of_nonneg (fun x => norm_nonneg (f x))).mp swapped
  refine ⟨joint,prod.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_),?_⟩
  · rw [eq]
    exact norm_tsum_le_tsum_norm (prod.1 p)
  · simp_rw [eq]
    rw [←swapped.of_norm.tsum_prod]
    exact (Equiv.prodComm _ _).tsum_eq C

end UV.ThermalPair.Graph
