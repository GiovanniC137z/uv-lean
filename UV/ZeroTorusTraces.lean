import UV.ZeroGridQuadrature
import UV.ZeroTorusCost

/-! Error in the simultaneous replacement of all complete torus vertices. The proof allows a different first variation at each vertex. The factors of readout and the signs of the logarithm are kept explicit. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft

set_option maxHeartbeats 1400000
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m d : ℝ}

open UV.ChargedGrid

omit [Fintype V] in
theorem product_gap (s : Finset V) (B : V → ℝ) (hB : ∀ i,0≤B i) (δ : ℝ)
    (hδ : 0≤δ) (f g : V → ℂ) (hf : ∀ i,‖f i‖ ≤ B i) (hg : ∀ i,‖g i‖ ≤ B i)
    (he : ∀ i,‖f i-g i‖ ≤ B i*δ) :
    ‖(∏ i∈s,f i) - ∏ i∈s,g i‖ ≤ s.card * (∏ i∈s,B i) * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx,Finset.prod_insert hx,
      Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    let p := ∏ i∈s,f i
    let q := ∏ i∈s,g i
    have hq : ‖q‖ ≤ ∏ i∈s,B i := by
      rw [show q = ∏ i∈s,g i from rfl,norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hg i)
    change ‖f x *p - g x *q‖ ≤ _
    rw [show f x *p - g x *q = f x*(p-q) + (f x-g x)*q by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (hf x) ih (norm_nonneg _) (hB x))
      (mul_le_mul (he x) hq (norm_nonneg _) (mul_nonneg (hB x) hδ))).trans_eq (by ring)

def convention (G : HeatSewing h t V (Fin 2)) (e : ℝ) :=
  ∏ v,(-(e^G.r v * ((2*π)^4)⁻¹ : ℝ) : ℂ)

def attenuate (a : ℝ) (q : Flow h t) (p : Fin 2 → K) :=
  ∏ v, ∏ i, light a (G.momenta v q p i)

def gridBlock (a m d : ℝ) (U : Tests h t (Fin 2)) (q : Flow h t) (p : Fin 2 → K)
    (first : ∀ v,Fin (G.r v)) (v : V) :=
  gridLog (first v) a (G.polarizations U v) (G.momenta v q p) m d

def continuumBlock (a m : ℝ) (U : Tests h t (Fin 2)) (q : Flow h t) (p : Fin 2 → K)
    (first : ∀ v,Fin (G.r v)) (v : V) :=
  Log.logTrace (first v) a (G.polarizations U v) (G.momenta v q p) m

theorem uniform_blocks (ha : 0<a) (hm : 0<m) (first : ∀ v,Fin (G.r v)) (j : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ (d : ℝ),0<d → d≤1 → ∀ (U : Tests h t (Fin 2))
      (q : Flow h t) (p : Fin 2 → K),
      ‖(∏ v,G.gridBlock a m d U q p first v) -
        (∏ v,G.continuumBlock a m U q p first v)‖ ≤ B*d^j := by
  choose C hC H using fun v => uniform_winding j hm ha (first v)
  refine ⟨(Finset.univ : Finset V).card * ∏ i,C i,mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => hC i)),?_⟩
  intro d hd hu U q p
  have h (v) := H v d hd hu (G.polarizations U v) (G.momenta v q p)
  exact product_gap Finset.univ C hC (d^j) (by positivity) _ _
    (fun v => (h v).2.1) (fun v => (h v).2.2) (fun v => (h v).1)

theorem normalized_density (ha : 0<a) (hm : 0<m) (e : ℝ) (U : Tests h t (Fin 2))
    (p : Fin 2 → K) (tree : Fin t → Chord h → K) (first : ∀ v,Fin (G.r v))
    (hc : G.Conserves p tree) (z : Chord h) :
    G.sewn a m e U p tree z =
      photonPart U (flow tree z) * G.convention e * G.attenuate a (flow tree z) p *
        ∏ v,G.continuumBlock a m U (flow tree z) p first v := by
  rw [←G.polarizedSewn_eq ha hm e U p tree first hc,polarizedSewn,convention,
    attenuate,Complex.ofReal_prod,photonPart,mul_assoc,mul_assoc,
    ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro v _
  simp only [polarizedLogVertex,continuumBlock,light,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

end UV.HeatLinkMarks.HeatSewing