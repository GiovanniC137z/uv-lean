import UV.OmegaPolarizedTransfer
import UV.ContinueOpeningGramTransport

/-! Hilbert completion of the physical CAR identification. A Fock
realization is specified by the canonical vacuum inner product on
polynomial vectors, with these vectors total. No relation between the
two realizations is required. -/

noncomputable section
open scoped InnerProductSpace
namespace UV.OmegaPolarization

variable {L R : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

/-- In the filled representation a general linear probe combines the
particle creators, hole creators, particle annihilators and hole annihilators.
The conjugate slot is written with its Riesz label. -/
inductive Word (L : Type*) where
  | scalar (c : ℂ)
  | probe (p h d k : L)
  | sum (a b : Word L)
  | prod (a b : Word L)

def Word.adj : Word L → Word L
  | .scalar c => .scalar (star c)
  | .probe p h d k => .probe d k p h
  | .sum a b => .sum a.adj b.adj
  | .prod a b => .prod b.adj a.adj

def Word.core : Word L → Op L
  | .scalar c => .coeff c
  | .probe p h d k => .endpoint p (innerSL ℂ h).toLinearMap (innerSL ℂ d).toLinearMap k
  | .sum a b => .add a.core b.core
  | .prod a b => .mul a.core b.core

def Word.move (U : L ≃ₗᵢ[ℂ] R) : Word L → Word R
  | .scalar c => .scalar c
  | .probe p h d k => .probe (U p) (U h) (U d) (U k)
  | .sum a b => .sum (a.move U) (b.move U)
  | .prod a b => .prod (a.move U) (b.move U)

theorem move_surjective (U : L ≃ₗᵢ[ℂ] R) : Function.Surjective (Word.move U) := by
  intro b
  refine ⟨b.move U.symm,?_⟩
  induction b <;> simp_all only [Word.move,LinearIsometryEquiv.apply_symm_apply]

theorem move_adj (U : L ≃ₗᵢ[ℂ] R) (a : Word L) : (a.move U).adj = a.adj.move U := by
  induction a <;> simp_all only [Word.adj,Word.move]

theorem move_core (U : L ≃ₗᵢ[ℂ] R) (a : Word L) :
    (a.move U).core = a.core.move U.toLinearEquiv := by
  induction a <;> simp_all only [Word.move,Word.core,Op.move,polarized_riesz]
  rfl

def Word.expect (a : Word L) := a.core.amplitude

theorem polynomial_vacuum (U : L ≃ₗᵢ[ℂ] R) (a : Word L) : (a.move U).expect = a.expect := by
  unfold Word.expect
  rw [move_core,bare_amplitude]

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

structure Realization (L H : Type*) [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  ket : Word L → H
  total : Dense (Submodule.span ℂ (Set.range ket) : Set H)
  inner_eq : ∀ a b, ⟪ket a,ket b⟫_ℂ = (a.adj.prod b).expect

/-- The full completed unitary, including the filled vector (the scalar
word 1), and its action on all canonical polynomial insertions. -/
theorem fock_unitary (U : L ≃ₗᵢ[ℂ] R) (A : Realization L H) (B : Realization R K) :
    ∃ V : H ≃ₗᵢ[ℂ] K, (∀ a, V (A.ket a) = B.ket (a.move U)) ∧
      ∀ (a : Word L) (X : H →L[ℂ] H) (Y : K →L[ℂ] K),
        (∀ b, X (A.ket b) = A.ket (a.prod b)) →
        (∀ b, Y (B.ket b) = B.ket ((a.move U).prod b)) →
        ∀ x, Y (V x) = V (X x) := by
  have hd : Dense (Submodule.span ℂ (Set.range (B.ket ∘ Word.move U)) : Set K) := by
    rw [Set.range_comp,Function.Surjective.range_eq (move_surjective U),Set.image_univ]
    exact B.total
  have hg (a b : Word L) :
      ⟪A.ket a,A.ket b⟫_ℂ = ⟪B.ket (a.move U),B.ket (b.move U)⟫_ℂ := by
    rw [A.inner_eq,B.inner_eq,move_adj]
    exact (polynomial_vacuum U (a.adj.prod b)).symm
  obtain ⟨V,hV⟩ := opening_gram_transport A.ket _ A.total hd hg
  change ∀ a, V (A.ket a) = B.ket (a.move U) at hV
  refine ⟨V,hV,?_⟩
  intro a X Y hX hY x
  let W := V.toContinuousLinearEquiv.toContinuousLinearMap
  have h : Y.comp W = W.comp X := by
    apply ContinuousLinearMap.ext_on A.total
    rintro _ ⟨b,rfl⟩
    change Y (V (A.ket b)) = V (X (A.ket b))
    rw [hV,hY,hX,hV,Word.move]
  exact DFunLike.congr_fun h x

/-- Orthogonal onsite projectors in the actual chiral coordinates.
The sign -1 selects the sea. -/
def slotProject (J : L ≃ₗᵢ[ℂ] R) (s : ℝ) (x : OmegaPair L R) : OmegaPair L R :=
  (2:ℂ)⁻¹ • (x + WithLp.toLp 2 ((s:ℂ) • J.symm x.snd,(s:ℂ) • J x.fst))

theorem projector_transport (J : L ≃ₗᵢ[ℂ] R) (s : ℝ) (x : OmegaPair L L) :
    slotProject J s (omegaPairedUnitary J x) =
      omegaPairedUnitary J (slotProject (LinearIsometryEquiv.refl ℂ L) s x) := by
  unfold slotProject
  rw [map_smul,map_add]
  congr 2
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change (s:ℂ) • J.symm (J x.snd) = (s:ℂ) • x.snd
    rw [J.symm_apply_apply]
  · exact (J.map_smul (s:ℂ) x.fst).symm

/-- A chirality-preserving link between mass slots with an independent
angular factor. Applying the formula twice, with conjugated scalars,
handles the return link and its endpoint charges. -/
theorem angular_link (J : L ≃ₗᵢ[ℂ] R) (A B : L → L) (C : R → R)
    (h : ∀ x, C (J x) = J (B x)) (s t : ℝ) (z : ℂ) (x : OmegaPair L L) :
    let p := slotProject J t (omegaPairedUnitary J x)
    let q := slotProject (LinearIsometryEquiv.refl ℂ L) t x
    z • slotProject J s (WithLp.toLp 2 (A p.fst,C p.snd)) =
      omegaPairedUnitary J (z • slotProject (LinearIsometryEquiv.refl ℂ L) s
        (WithLp.toLp 2 (A q.fst,B q.snd))) := by
  dsimp only
  rw [projector_transport,omega_diagonal_identification J A B C h,projector_transport,map_smul]

end UV.OmegaPolarization
