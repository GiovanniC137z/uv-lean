import UV.ContinueOmegaResultTransfer
import UV.ContinueCompressedModesFockWick
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory Filter
namespace UV.OmegaPolarization
open FermionWick
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-! On the locked plane the two mass polarizations are coordinatized by
their multiplicity vectors. Use the contragredient, not a second ket,
for the filled slot. The exterior algebra is the finite excitation core.
All transfer limits below are taken on scalar matrix elements. -/

abbrev Slots (E : Type*) [AddCommGroup E] [Module ℂ E] := E × Module.Dual ℂ E

def polarized (U : E ≃ₗ[ℂ] F) : Slots E ≃ₗ[ℂ] Slots F :=
  U.prodCongr U.symm.dualMap

def liftSlots (U : E ≃ₗ[ℂ] F) := ExteriorAlgebra.map (polarized U).toLinearMap

theorem inverse_lift (U : E ≃ₗ[ℂ] F) (z : Fock (Slots E)) :
    liftSlots U.symm (liftSlots U z) = z := by
  have h : (liftSlots U.symm).comp (liftSlots U) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change liftSlots U.symm (liftSlots U (ExteriorAlgebra.ι ℂ x)) = ExteriorAlgebra.ι ℂ x
    simp only [liftSlots,ExteriorAlgebra.map_apply_ι,LinearEquiv.coe_coe]
    congr 1
    exact (polarized U).symm_apply_apply x
  exact DFunLike.congr_fun h z

theorem vacuum_lift (U : E ≃ₗ[ℂ] F) (z : Fock (Slots E)) :
    vacuum (liftSlots U z) = vacuum z := by
  have h : vacuum.comp (liftSlots U) = vacuum := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    simp [liftSlots,vacuum]
  exact DFunLike.congr_fun h z

theorem contract_lift (U : E ≃ₗ[ℂ] F) (d : Module.Dual ℂ (Slots E)) (z : Fock (Slots E)) :
    annihilate ((polarized U).symm.dualMap d) (liftSlots U z) =
      liftSlots U (annihilate d z) := by
  induction z using CliffordAlgebra.left_induction (0 : QuadraticForm ℂ (Slots E)) with
  | algebraMap r =>
    rw [AlgHom.commutes]
    simp only [annihilate,CliffordAlgebra.contractLeft_algebraMap,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | ι_mul z x ih =>
    have hm : liftSlots U (CliffordAlgebra.ι 0 x) =
        CliffordAlgebra.ι 0 (polarized U x) := ExteriorAlgebra.map_apply_ι _ _
    unfold annihilate at *
    rw [map_mul,hm,CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι_mul,
      ih,LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply,map_sub,map_smul,map_mul,hm]

/-- A canonical field with particle creation, hole creation and both
annihilations. Independent entries include individual endpoint operators. -/
def car (p : E) (h : Module.Dual ℂ E) (d : Module.Dual ℂ E) (k : E) :=
  field (M := Slots E) (p,h)
    ((d.comp (LinearMap.fst ℂ E (Module.Dual ℂ E))) +
      ((Module.Dual.eval ℂ E k).comp (LinearMap.snd ℂ E (Module.Dual ℂ E))))

theorem car_lift (U : E ≃ₗ[ℂ] F) (p : E) (h d : Module.Dual ℂ E) (k : E)
    (z : Fock (Slots E)) :
    car (U p) (U.symm.dualMap h) (U.symm.dualMap d) (U k) (liftSlots U z) =
      liftSlots U (car p h d k z) := by
  let D : Module.Dual ℂ (Slots E) := d.comp (LinearMap.fst ℂ E _) +
    (Module.Dual.eval ℂ E k).comp (LinearMap.snd ℂ E _)
  have hD : (U.symm.dualMap d).comp (LinearMap.fst ℂ F (Module.Dual ℂ F)) +
      (Module.Dual.eval ℂ F (U k)).comp (LinearMap.snd ℂ F _) =
      (polarized U).symm.dualMap D := by rfl
  unfold car field
  rw [hD,LinearMap.add_apply,contract_lift,LinearMap.add_apply,map_add]
  change ExteriorAlgebra.ι ℂ (polarized U (p,h)) * liftSlots U z + _ =
    liftSlots U (ExteriorAlgebra.ι ℂ (p,h) * z) + _
  simp only [map_mul,liftSlots,ExteriorAlgebra.map_apply_ι,LinearEquiv.coe_coe,D]

/-- The physical dual really is the conjugate slot on Riesz vectors. -/
theorem polarized_riesz {L R : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] (U : L ≃ₗᵢ[ℂ] R) (x : L) :
    U.toLinearEquiv.symm.dualMap (innerSL ℂ x).toLinearMap =
      (innerSL ℂ (U x)).toLinearMap := by
  ext y
  obtain ⟨z,rfl⟩ := U.surjective y
  change inner ℂ x (U.symm (U z)) = inner ℂ (U x) (U z)
  rw [U.symm_apply_apply,U.inner_map_map]

/-- Finite cutoffs of the CAR action. Scalars may depend on all external
fields, links, depths and sources. Products include the Gauss square and
ordered Taylor polynomials of the time slices. -/
inductive Op (E : Type*) [AddCommGroup E] [Module ℂ E] where
  | coeff (c : ℂ)
  | endpoint (p : E) (h d : Module.Dual ℂ E) (k : E)
  | add (a b : Op E)
  | mul (a b : Op E)

def Op.eval : Op E → Module.End ℂ (Fock (Slots E))
  | .coeff c => c • LinearMap.id
  | .endpoint p h d k => car p h d k
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval.comp b.eval

def Op.move (U : E ≃ₗ[ℂ] F) : Op E → Op F
  | .coeff c => .coeff c
  | .endpoint p h d k => .endpoint (U p) (U.symm.dualMap h) (U.symm.dualMap d) (U k)
  | .add a b => .add (a.move U) (b.move U)
  | .mul a b => .mul (a.move U) (b.move U)

theorem action_lift (U : E ≃ₗ[ℂ] F) (a : Op E) (z : Fock (Slots E)) :
    (a.move U).eval (liftSlots U z) = liftSlots U (a.eval z) := by
  induction a generalizing z with
  | coeff c => simp [Op.move,Op.eval]
  | endpoint p h d k => exact car_lift U p h d k z
  | add a b ha hb => simp only [Op.move,Op.eval,LinearMap.add_apply,ha,hb,map_add]
  | mul a b ha hb => simp only [Op.move,Op.eval,LinearMap.comp_apply,hb,ha]

def Op.amplitude (a : Op E) : ℂ := vacuum (a.eval 1)

theorem bare_amplitude (U : E ≃ₗ[ℂ] F) (a : Op E) :
    (a.move U).amplitude = a.amplitude := by
  have h := action_lift U a 1
  rw [map_one] at h
  unfold Op.amplitude
  rw [h,vacuum_lift]

variable {X Ω I : Type*} [MeasurableSpace Ω]

/-- Use the same boundary and photon measure for every approximant.
Equality precedes passage to any directed transfer limit. -/
def prepared (μ : Measure Ω) (a : Ω → Op E) := ∫ ω, (a ω).amplitude ∂μ

theorem prepared_eq (U : E ≃ₗ[ℂ] F) (μ : Measure Ω) (a : Ω → Op E) :
    prepared μ (fun ω => (a ω).move U) = prepared μ a := by
  simp only [prepared,bare_amplitude]

theorem transfer_limit_iff (U : E ≃ₗ[ℂ] F) (μ : Measure Ω) (a : I → Ω → Op E)
    (l : Filter I) (v : ℂ) :
    Tendsto (fun i => prepared μ (fun ω => (a i ω).move U)) l (nhds v) ↔
    Tendsto (fun i => prepared μ (a i)) l (nhds v) := by
  simp only [prepared_eq]

/-- For convergent cutoffs no uniform convergence of the derivatives is
required. The normalized functions agree before taking any derivatives. -/
theorem source_derivatives [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : E ≃ₗ[ℂ] F) (μ : Measure Ω) (a : X → I → Ω → Op E)
    (l : Filter I) [l.NeBot] (v w : X → ℂ)
    (hv : ∀ x, Tendsto (fun i => prepared μ (a x i)) l (nhds (v x)))
    (hw : ∀ x, Tendsto (fun i => prepared μ (fun ω => (a x i ω).move U)) l (nhds (w x)))
    (n : ℕ) :
    w = v ∧ (ContDiff ℝ n (fun x => w x / w 0) ↔ ContDiff ℝ n (fun x => v x / v 0)) ∧
    iteratedFDeriv ℝ n (fun x => w x / w 0) = iteratedFDeriv ℝ n (fun x => v x / v 0) := by
  have h : w = v := funext fun x => tendsto_nhds_unique
    ((transfer_limit_iff U μ (a x) l _).mp (hw x)) (hv x)
  subst w
  exact ⟨rfl,Iff.rfl,rfl⟩

/-- Individual signed Wick terms, with arbitrary scalar angular, photon
and contact factors. No cancellation or change of integration variables. -/
def graph {A : Type*} (g : List (Edge A)) (c : ℂ)
    (v : A → Slots E) (d : A → Module.Dual ℂ (Slots E)) :=
  c * (g.map (edgeWeight (fun i j => d i (v j)))).prod

theorem graph_eq {A : Type*} (U : E ≃ₗ[ℂ] F) (g : List (Edge A)) (c : ℂ)
    (v : A → Slots E) (d : A → Module.Dual ℂ (Slots E)) :
    graph g c (fun j => polarized U (v j)) (fun i => (polarized U).symm.dualMap (d i)) =
    graph g c v d := by
  simp only [graph,LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply]

theorem graph_bound_iff {A : Type*} (U : E ≃ₗ[ℂ] F) (μ : Measure Ω)
    (g : I → List (Edge A)) (c : I → Ω → ℂ)
    (v : I → Ω → A → Slots E) (d : I → Ω → A → Module.Dual ℂ (Slots E))
    (B : ℝ) :
    let ref := fun i ω => graph (g i) (c i ω) (v i ω) (d i ω)
    let phy := fun i ω => graph (g i) (c i ω) (fun j => polarized U (v i ω j))
      (fun j => (polarized U).symm.dualMap (d i ω j))
    ((∀ i, Integrable (phy i) μ) ∧ Summable (fun i => ∫ ω, ‖phy i ω‖ ∂μ) ∧
      (∑' i, ∫ ω, ‖phy i ω‖ ∂μ) ≤ B) ↔
    ((∀ i, Integrable (ref i) μ) ∧ Summable (fun i => ∫ ω, ‖ref i ω‖ ∂μ) ∧
      (∑' i, ∫ ω, ‖ref i ω‖ ∂μ) ≤ B) := by
  simp only [graph_eq]

end UV.OmegaPolarization
