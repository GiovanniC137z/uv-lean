import UV.OmegaFockIdentification

/-! Endpoint fields and source-dependent evolution on the entire
retained chiral block. The change of coordinates is fixed across time,
the external sources, both angular orientations and the radial path. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace UV.OmegaPolarization
variable {L R : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R]

/-- In the filled representation a canonical charged creator creates
the positive projection and removes a hole in the negative projection. -/
def charged (J : L ≃ₗᵢ[ℂ] R) (x : OmegaPair L R) : Word (OmegaPair L R) :=
  .probe (slotProject J 1 x) 0 0 (slotProject J (-1) x)

theorem charged_transport (J : L ≃ₗᵢ[ℂ] R) (x : OmegaPair L L) :
    let U := omegaPairedUnitary J
    let a := charged (LinearIsometryEquiv.refl ℂ L) x
    let b := charged J (U x)
    b = a.move U ∧ b.adj = a.adj.move U := by
  dsimp only
  have h : charged J (omegaPairedUnitary J x) =
      (charged (LinearIsometryEquiv.refl ℂ L) x).move (omegaPairedUnitary J) := by
    simp only [charged,Word.move,map_zero,projector_transport]
  exact ⟨h,by rw [h,move_adj]⟩

/-- A single charged arrow in the action including its link weight.
Its adjoint and arbitrary ordered products use the same identification. -/
def arrow (J : L ≃ₗᵢ[ℂ] R) (x y : OmegaPair L R) (z : ℂ) :=
  (Word.scalar z).prod ((charged J x).prod (charged J y).adj)

theorem arrow_and_square (J : L ≃ₗᵢ[ℂ] R) (x y : OmegaPair L L) (z : ℂ) :
    let U := omegaPairedUnitary J
    let a := arrow (LinearIsometryEquiv.refl ℂ L) x y z
    let b := arrow J (U x) (U y) z
    b = a.move U ∧ b.adj = a.adj.move U ∧ b.prod b = (a.prod a).move U := by
  intro U a b
  have h : b = a.move U := by
    unfold b a U arrow
    rw [(charged_transport J x).1,(charged_transport J y).2]
    rfl
  rw [h,move_adj]
  exact ⟨rfl,rfl,rfl⟩

theorem time_derivative (J : L ≃ₗᵢ[ℂ] R) {f : ℝ → OmegaPair L L}
    {v : OmegaPair L L} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => omegaPairedUnitary J (f s)) (omegaPairedUnitary J v) t := by
  let A := (omegaPairedUnitary J).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact A.hasFDerivAt.comp_hasDerivAt t h

/-- The phase on the hole is the conjugate phase even for nonreal links. -/
theorem hole_phase (q θ : ℝ) (v : L) :
    (innerSL ℂ (Complex.exp ((q*θ:ℝ)*Complex.I) • v)).toLinearMap =
      Complex.exp ((-q*θ:ℝ)*Complex.I) • (innerSL ℂ v).toLinearMap := by
  apply LinearMap.ext
  intro x
  change inner ℂ (_ • v) x = _ * inner ℂ v x
  rw [inner_smul_left,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

/-- No identification of the two background evolutions is assumed.
Each is given by the action of its own CAR polynomials on its own
dense domain. The ordered product can include field insertions or
Euclidean exponentials, in any order. -/
inductive Slice (L : Type*) where
  | insert (w : Word L)
  | evolve (t : ℝ) (w : Word L)

def Slice.move (U : L ≃ₗᵢ[ℂ] R) : Slice L → Slice R
  | .insert w => .insert (w.move U)
  | .evolve t w => .evolve t (w.move U)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def Slice.op (X : Word L → H →L[ℂ] H) : Slice L → (H →L[ℂ] H)
  | .insert w => X w
  | .evolve t w => NormedSpace.exp ℂ ((-t:ℂ) • X w)

def readSlab (A : Realization L H) (X : Word L → H →L[ℂ] H) (s : List (Slice L)) :=
  ⟪A.ket (.scalar 1),(s.map (Slice.op X)).prod (A.ket (.scalar 1))⟫_ℂ

theorem slab_eq (J : L ≃ₗᵢ[ℂ] R)
    (A : Realization (OmegaPair L L) H) (B : Realization (OmegaPair L R) K)
    (X : Word (OmegaPair L L) → H →L[ℂ] H) (Y : Word (OmegaPair L R) → K →L[ℂ] K)
    (hX : ∀ a b, X a (A.ket b) = A.ket (a.prod b))
    (hY : ∀ a b, Y a (B.ket b) = B.ket (a.prod b))
    (s : List (Slice (OmegaPair L L))) :
    readSlab B Y (s.map (Slice.move (omegaPairedUnitary J))) = readSlab A X s := by
  let U := omegaPairedUnitary J
  obtain ⟨V,hv,h⟩ := fock_unitary U A B
  have mark (a : Word (OmegaPair L L)) := h a (X a) (Y (a.move U)) (hX a) (hY _)
  have step (a : Slice (OmegaPair L L)) (x : H) :
      Slice.op Y (a.move U) (V x) = V (Slice.op X a x) := by
    cases a with
    | insert w => exact mark w x
    | evolve t w => exact omega_bounded_transfer_exp V _ _ (mark w) t x
  have word (l : List (Slice (OmegaPair L L))) (x : H) :
      ((l.map (Slice.move U)).map (Slice.op Y)).prod (V x) =
      V ((l.map (Slice.op X)).prod x) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,List.prod_cons,ContinuousLinearMap.mul_apply,ih,step]
  have vac : V (A.ket (.scalar 1)) = B.ket (.scalar 1) := hv _
  unfold readSlab
  rw [←vac,word,V.inner_map_map]


/-- The entire source family, including any transfer cutoff and the
common normal preparation. Only the reference limit is needed. In
particular, existence of mixed derivatives transfers before taking
their values. There is no interchange of limits with differentiation. -/
theorem normalized_slab_sources {Ω I S : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (μ : Measure Ω)
    (J : L ≃ₗᵢ[ℂ] R)
    (A : Realization (OmegaPair L L) H) (B : Realization (OmegaPair L R) K)
    (X : Word (OmegaPair L L) → H →L[ℂ] H) (Y : Word (OmegaPair L R) → K →L[ℂ] K)
    (hX : ∀ a b, X a (A.ket b) = A.ket (a.prod b))
    (hY : ∀ a b, Y a (B.ket b) = B.ket (a.prod b))
    (s : S → I → Ω → List (Slice (OmegaPair L L))) (l : Filter I) [l.NeBot]
    (Z : S → ℂ) (hz : Z 0 ≠ 0)
    (lim : ∀ z, Tendsto (fun i => ∫ ω, readSlab A X (s z i ω) ∂μ) l (𝓝 (Z z))) :
    let G := fun z i ω => readSlab B Y ((s z i ω).map (Slice.move (omegaPairedUnitary J)))
    let W := fun z => limUnder l (fun i => ∫ ω,G z i ω ∂μ)
    (∀ z i, Integrable (G z i) μ ↔ Integrable (fun ω => readSlab A X (s z i ω)) μ) ∧
    (∀ z, Tendsto (fun i => ∫ ω,G z i ω ∂μ) l (𝓝 (Z z))) ∧
    W = Z ∧ W 0 ≠ 0 ∧ ∀ n : ℕ,
      (ContDiff ℝ n (fun z => W z/W 0) ↔ ContDiff ℝ n (fun z => Z z/Z 0)) ∧
      iteratedFDeriv ℝ n (fun z => W z/W 0) = iteratedFDeriv ℝ n (fun z => Z z/Z 0) := by
  intro G W
  have eq (z : S) (i : I) : G z i = fun ω => readSlab A X (s z i ω) :=
    funext fun ω => slab_eq J A B X Y hX hY _
  have h (z : S) : Tendsto (fun i => ∫ ω,G z i ω ∂μ) l (𝓝 (Z z)) := by
    simp_rw [eq]
    exact lim z
  have he : W = Z := funext fun z => (h z).limUnder_eq
  refine ⟨fun z i => by rw [eq],h,he,?_⟩
  rw [he]
  exact ⟨hz,fun _ => ⟨Iff.rfl,rfl⟩⟩

end UV.OmegaPolarization
