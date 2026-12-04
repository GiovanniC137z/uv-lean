import UV.HeatLinkSourceOrders
import UV.HeatLinkSourceJets
import UV.HeatLinkPhysicalCollar

/-! Taylor jet of the finite Fourier compression of the straight-chord
action, including the free determinant, endpoint minors and all spin indices.
Fourier transfer is derived by reassembling the action on each plane wave. -/
noncomputable section
open Classical Finset MeasureTheory Polynomial Matrix Real UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.ElectricOrders
variable {b : NormalReciprocalBasis} {I : Type*} [Fintype I]

def frequency (p : I→NormalReciprocalLattice b) (k : NormalReciprocalLattice b) {n : ℕ} (s : Fin n→I) :=
  k+∑ j,p (s j)

def chord (σ : ℝ) (u : I→UnitVector OSFourSpace) (p : I→NormalReciprocalLattice b)
    (k : NormalReciprocalLattice b) {n : ℕ} (s : Fin n→I) : DiracMatrix :=
  ∫ z,(phase k z * ∏ j,chordLeg (u (s j)) (p (s j)) 0 z) • spinKernel σ z

def hop (σ : ℝ) (u : I→UnitVector OSFourSpace) (p : I→NormalReciprocalLattice b) (a : I→ℂ)
    (n : ℕ) (l k : NormalReciprocalLattice b) : DiracMatrix :=
  ∑ s : Fin n→I, if frequency p k s=l then (∏ j,a (s j)) • chord σ u p k s else 0

theorem hop_fourier {σ : ℝ} (hs : 0<σ) (u : I→UnitVector OSFourSpace) (p : I→NormalReciprocalLattice b)
    (a : I→ℂ) (k : NormalReciprocalLattice b) (x : OSFourSpace) (n : ℕ) :
    (∫ z,(phase k (x+z)*iteratedDeriv n (planeWilson u (fun j => (p j:OSFourSpace)) a x z) 0) • spinKernel σ z) =
      ∑ l∈univ.image (frequency p k : (Fin n→I)→_),phase l x • hop σ u p a n l k := by
  rw [source_hop_order hs]
  have form (s : Fin n→I) : chord σ u p k s =
      contactAverage (twoBandPathFractions n) σ (u ∘ s) (chordShift 0 (fun j => -(p (s j):OSFourSpace)))
        (frequency p k s) := by
    have H := straight_chord_fourier hs (u ∘ s) (fun j => (p (s j):OSFourSpace)) k 0
    simpa only [chord,frequency,Function.comp_apply,zero_add,phase,inner_zero_left,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_smul,Submodule.coe_add,Submodule.coe_sum] using H
  simp only [hop,Finset.smul_sum,smul_ite,smul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have mem : frequency p k s∈univ.image (frequency p k : (Fin n→I)→_) := mem_image_of_mem _ (mem_univ s)
  rw [sum_ite_eq,if_pos mem]
  simp only [smul_smul,form,frequency,Submodule.coe_add,Submodule.coe_sum]
  rw [mul_comm]

abbrev Carrier (L : Type) := Fin 4 × L
variable {L : Type} [Fintype L] [DecidableEq L]
/- A finite compression uses L = S for the finite set S of retained modes
and k the inclusion S → Λ*. All matrix identities hold for any indexing. -/
def freeSymbol (m σ : ℝ) (k : OSFourSpace) := (m:ℂ) • (1:DiracMatrix)+kinetic σ k
def freeBlock (m σ : ℝ) (mode : L→NormalReciprocalLattice b) : Matrix (Carrier L) (Carrier L) ℂ :=
  blockDiagonal (fun k => freeSymbol m σ (mode k))
def inverseBlock (m σ : ℝ) (mode : L→NormalReciprocalLattice b) : Matrix (Carrier L) (Carrier L) ℂ :=
  blockDiagonal (fun k => propagator m σ (mode k))

theorem free_product {m : ℝ} (hm : 0<m) (σ : ℝ) (mode : L→NormalReciprocalLattice b) :
    freeBlock m σ mode * inverseBlock m σ mode=1 := by
  rw [freeBlock,inverseBlock,←blockDiagonal_mul,←blockDiagonal_one]
  congr 1
  funext k
  let v : OSFourSpace := mode k
  let w := exp (-(σ^2*‖v‖^2)) • v
  have hsym : freeSymbol m σ v=freeDiracSymbol m w := by
    change _ = compressedCliffordVertex w + (m:ℂ) • (1:DiracMatrix)
    rw [freeSymbol,add_comm]; exact congrArg (· + (m:ℂ) • (1:DiracMatrix)) (map_smul compressedCliffordVertex _ _).symm
  change freeSymbol m σ v*(freeSymbol m σ v)⁻¹=1
  rw [hsym,Matrix.inv_eq_right_inv (freeDiracSymbol_mul_propagator hm w)]
  exact freeDiracSymbol_mul_propagator hm w

/-- Factor one electric variable out of every positively marked visit.
Order n of the determinant uses only the first n jets of each entry. -/
def interaction (mode : L→NormalReciprocalLattice b) (σ : ℝ) (u : I→UnitVector OSFourSpace)
    (p : I→NormalReciprocalLattice b) (a : I→ℂ) (n : ℕ) :
    Matrix (Carrier L) (Carrier L) ℂ[X] := fun l k =>
    ∑ q∈range n,monomial q (((q+1).factorial:ℂ)⁻¹*(hop σ u p a (q+1) (mode l.2) (mode k.2)) l.1 k.1)

omit [Fintype L] [DecidableEq L] in
theorem interaction_coeff (mode : L→NormalReciprocalLattice b) (σ : ℝ) (u : I→UnitVector OSFourSpace)
    (p : I→NormalReciprocalLattice b) (a : I→ℂ) (n q : ℕ) (hq : q<n) (l k : Carrier L) :
    ((interaction mode σ u p a n) l k).coeff q =
      ((q+1).factorial:ℂ)⁻¹*(hop σ u p a (q+1) (mode l.2) (mode k.2)) l.1 k.1 := by
  simp [interaction,Polynomial.finset_sum_coeff,coeff_monomial,mem_range.mpr hq]

/-- Acting on this jet multiplies each charged matrix element on its
outgoing spin index by the physical free inverse. -/
theorem left_free (m σ : ℝ) (mode : L→NormalReciprocalLattice b) {K : Type*}
    (H : Matrix (Carrier L) K ℂ[X]) (l : Carrier L) (k : K) :
    (C.mapMatrix (inverseBlock m σ mode)*H) l k=∑ j,C ((propagator m σ (mode l.2)) l.1 j)*H (j,l.2) k := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,inverseBlock,blockDiagonal_apply,apply_ite]

/-- The finite source itself, with arbitrary finite endpoint probes. Its
electric coefficient is organized by the visits of the same charged action. -/
theorem source_order {E : Type} [Fintype E] [DecidableEq E] {m : ℝ} (hm : 0<m) (σ : ℝ)
    (mode : L→NormalReciprocalLattice b) (u : I→UnitVector OSFourSpace)
    (p : I→NormalReciprocalLattice b) (a : I→ℂ) (n : ℕ)
    (U : Matrix E (Carrier L) ℂ[X]) (V : Matrix (Carrier L) E ℂ[X]) :
    let F := (C:ℂ→+*ℂ[X]).mapMatrix (freeBlock m σ mode)
    let B := (C:ℂ→+*ℂ[X]).mapMatrix (inverseBlock m σ mode)
    let K := interaction mode σ u p a n
    (Matrix.fromBlocks (F+(X:ℂ[X]) • K) V (-U) 0).det.coeff n =
      (freeBlock m σ mode).det * ∑ k∈range (n+1),(words (B*K) U (B*V) k).coeff (n-k) := by
  intro F B K
  have inv : F*B=1 := by
    change C.mapMatrix _ * C.mapMatrix _=1
    rw [←map_mul,free_product hm]
    ext i j
    simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.one_apply,apply_ite]
  exact free_bordered_order (freeBlock m σ mode) B K U V n inv

end UV.HeatLinkMarks.ElectricOrders
