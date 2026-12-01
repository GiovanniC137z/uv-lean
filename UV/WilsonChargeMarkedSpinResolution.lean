import UV.WilsonChargeWickProjectionHops
import UV.WilsonChargeConnectedSource

/-! Finite resolution of actual positive-order dressed matrix entries into
spinor hops and spatial Fourier projections. The placement of all marks is
shared by the spin, translation and Gaussian factors. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

abbrev SpinHopChoice := Fin 4 × (Fin 4 × Bool)

def visitSpinEntry (m w : ℝ) (h : Fin 4→ℝ) (i k : FourierSpinSlot) (c : SpinHopChoice) :=
  let j := c.2.1
  freeDiracPropagator (wilsonCosineMass m w i.2 h) (wilsonSineMomentum i.2 h) i.1 c.1 *
    wilsonVisitSpin j (portSign c.2.2) (h j) w c.1 k.1

def visitHopLength (h : Fin 4→ℝ) (c : SpinHopChoice) := if c.2.2 then h c.2.1 else -(h c.2.1)

/-- A positive-order matrix entry retains the full physical free inverse,
the spin insertion, the translated incoming momentum and a single signed hop. -/
theorem dressed_entry_spin_resolution {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (X : Fin 4→Bool→Torus→ℝ) {p : ℕ} (hp : p≠0) (e : ℝ) (i k : FourierSpinSlot) :
    sampleDressedMark m w h X p e i k = ∑ c : SpinHopChoice,visitSpinEntry m w h i k c*
      sampleHop i.2 k.2 c.2.1 (visitHopLength h c) (fun x => phaseMark p e (X c.2.1 c.2.2 x)) := by
  have ne : (wilsonPrincipal m w i.2:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<wilsonPrincipal m w i.2 by unfold wilsonPrincipal; positivity).ne'
  simp only [sampleDressedMark,hp,if_false,applySpin,sampleSection,id_eq,free_multiplier_physical hm hw,
    Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,visitSpinEntry,visitHopLength,portSign,Fintype.sum_bool,if_true,if_false]
  apply sum_congr rfl
  intro u _
  rw [←mul_assoc]
  field_simp
  simp only [Finset.mul_sum,mul_add]
  apply sum_congr rfl
  intro j _
  simp only [Bool.false_eq_true,if_false]
  ring

/-- A product of genuine dressed entries for an arbitrary finite set of
positive-order vertices. Every term uses exactly the owner map of the
original marks for its Fourier projection and oriented interval readouts. -/
theorem physical_marked_spin_projection {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (X : Fin 4→Bool→Torus→ℝ) {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} (owner : Fin p→V)
    (surj : Function.Surjective owner) (i k : V→FourierSpinSlot) :
    let n := fun v => (univ.filter (fun j => owner j=v)).card
    (∏ v,sampleDressedMark m w h X (n v) 0 (i v) (k v)) =
      ∑ c : V→SpinHopChoice, (∏ v,visitSpinEntry m w h (i v) (k v) (c v))*
        ∫ x, (markedHopPhase p (fun v => (c v).2.1) (fun v => (k v).2) (fun v => visitHopLength h (c v))*
          chargedProjection (fun v => (i v).2) (fun v => (k v).2) x)*
          ((∏ j,X (c (owner j)).2.1 (c (owner j)).2.2 (x (owner j)):ℝ):ℂ)
          ∂Measure.pi (fun _ : V => normalizedTorusVolume) := by
  intro n
  have pos (v : V) : n v≠0 := by
    obtain ⟨j,hj⟩ := surj v
    exact Nat.ne_of_gt (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  simp only [dressed_entry_spin_resolution hm hw h X (pos _),Fintype.prod_sum,prod_mul_distrib]
  apply sum_congr rfl
  intro c _
  exact congrArg (_ * ·) (sampleHop_phase_jet_product owner (fun v => (c v).2.1)
    (fun v => (i v).2) (fun v => (k v).2) (fun v => visitHopLength h (c v)) (fun v => X (c v).2.1 (c v).2.2))

end UV.WilsonCharge
