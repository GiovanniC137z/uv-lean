import UV.SectorPlaneNormalCoarea
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! A GT normal Dirac is evaluated relative to orthonormal carrier and normal
coordinates on one specified copy. Spatial position is retained throughout. -/

noncomputable section
namespace UV.SectorPlane
open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Plane.NormalGT (diamond : Plane E) := (ℝ ∙ (diamond.Ghat : E))ᗮ

def Plane.normalEvent (diamond : Plane E) (z : (ℝ × Spatial) × diamond.NormalGT) : E × Spatial :=
  (((z.1.1+diamond.b_s) • (diamond.Ghat : E)) + (z.2 : E),z.1.2)

theorem Plane.normal_projection (diamond : Plane E) (X : E) :
    diamond.transverse X ∈ diamond.NormalGT := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [Plane.transverse,inner_sub_right,real_inner_smul_right,diamond.inner_carrier_self]

theorem Plane.normal_event_coordinates (diamond : Plane E) (t : ℝ) (x : Spatial) (y : diamond.NormalGT) :
    diamond.centeredGT (diamond.normalEvent ((t,x),y)).1=t ∧
      diamond.transverse (diamond.normalEvent ((t,x),y)).1=(y:E) ∧
      (diamond.normalEvent ((t,x),y)).2=x := by
  have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  simp [Plane.centeredGT,Plane.transverse,Plane.normalEvent,inner_add_right,real_inner_smul_right,
    diamond.inner_carrier_self,hy]

theorem Plane.reconstruct_normal_event (diamond : Plane E) (X : E) (x : Spatial) :
    diamond.normalEvent ((diamond.centeredGT X,x),⟨diamond.transverse X,diamond.normal_projection X⟩)=(X,x) := by
  simp [Plane.normalEvent,Plane.centeredGT,Plane.transverse]

theorem Plane.normal_frame_norm (diamond : Plane E) (t : ℝ) (y : diamond.NormalGT) :
    ‖t • (diamond.Ghat : E)+(y:E)‖^2=t^2+‖(y:E)‖^2 := by
  have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  simp [norm_add_sq_real,real_inner_smul_left,hy,norm_smul,diamond.Ghat.property,Real.norm_eq_abs,sq_abs]

theorem Plane.normal_event_zero (diamond : Plane E) (z : ℝ × Spatial) :
    diamond.normalEvent (z,0)=diamond.embedGTL z.1 z.2 := by simp [Plane.normalEvent,Plane.embedGTL]

theorem Plane.normalEvent_continuous (diamond : Plane E) : Continuous diamond.normalEvent := by
  unfold Plane.normalEvent
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem Plane.normalEvent_measurable (diamond : Plane E) : Measurable diamond.normalEvent := by
  unfold Plane.normalEvent
  have ht : Measurable (fun z : (ℝ × Spatial) × diamond.NormalGT => z.1.1+diamond.b_s) :=
    (measurable_fst.comp measurable_fst).add_const diamond.b_s
  have hy : Measurable (fun z : (ℝ × Spatial) × diamond.NormalGT => (z.2:E)) :=
    measurable_subtype_coe.comp measurable_snd
  exact ((ht.smul_const (diamond.Ghat:E)).add hy).prodMk (measurable_snd.comp measurable_fst)

/-- Ambient distribution in the affine orthonormal chart, with Lebesgue
measure in its four intrinsic variables and a Dirac in its normal slot. -/
def Plane.lockedMeasure (diamond : Plane E) : Measure (E × Spatial) :=
  (volume.prod (Measure.dirac (0:diamond.NormalGT))).map diamond.normalEvent

/-- Integrating the single normal delta gives the induced four-dimensional measure. -/
theorem Plane.labelled_coarea (diamond : Plane E) {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (F : E × Spatial → B) (hF : StronglyMeasurable F) :
    (∫ z,F z ∂diamond.lockedMeasure) = ∫ z : ℝ × Spatial, F (diamond.embedGTL z.1 z.2) := by
  rw [Plane.lockedMeasure,integral_map diamond.normalEvent_measurable.aemeasurable hF.aestronglyMeasurable,
    Measure.prod_dirac]
  change (∫ y, (F ∘ diamond.normalEvent) y ∂Measure.map (fun x : ℝ × Spatial => (x,(0:diamond.NormalGT))) volume) = _
  rw [integral_map measurable_prodMk_right.aemeasurable (hF.comp_measurable diamond.normalEvent_measurable).aestronglyMeasurable]
  simp only [Function.comp_apply,Plane.normal_event_zero]

/-- In the diagonal chart the same ambient distribution acts on space-dependent
tests by the product of the coordinate deltas, with its arclength Jacobian. -/
theorem equal_component_spatial_coarea {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (n : ℕ) (s : Sector) (b : ℝ) (F : EqualGT n × Spatial → B)
    (hF : StronglyMeasurable F)
    (hi : Integrable (fun z : ℝ × Spatial => F ((z.1+b) • (equalCarrier n : EqualGT n),z.2))) :
    (∫ z,F z ∂(Plane.mk s b (equalCarrier n)).lockedMeasure) =
      Real.sqrt ((n:ℝ)+1) • ∫ x : Spatial, ∫ t : ℝ, ∫ y : Fin n → ℝ,
        F (WithLp.toLp 2 (Sum.elim (fun _ : Unit => t) y),x) ∂Measure.pi (fun _ => Measure.dirac t) := by
  rw [(Plane.mk s b (equalCarrier n)).labelled_coarea F hF]
  change (∫ z : ℝ × Spatial,F ((z.1+b) • (equalCarrier n : EqualGT n),z.2)) = _
  rw [show (volume : Measure (ℝ × Spatial))=volume.prod volume from rfl,integral_prod_symm _ hi,←integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => equal_component_normal_delta n b (fun v => F (v,x))

/-- The density receives the GT length factor once on each support; the
matter sign multiplies the unit of that same copy in the vector integral. -/
theorem directed_ambient_action [CompleteSpace E] {I : Type*} (copies : Finset I)
    (diamond : I → Plane E) (ε : Evolution) (ell : ℝ) (n : ℕ)
    (L : I → E × Spatial → ℝ) (hL : ∀ i, StronglyMeasurable (L i)) :
    (∑ i ∈ copies, (∫ z,ell^n*L i z ∂(diamond i).lockedMeasure) •
      ((diamond i).eta ε • ((diamond i).poleUnit : E))) =
    ∑ i ∈ copies, ∫ z : ℝ × Spatial,
      (ell^n*L i ((diamond i).embedGTL z.1 z.2)) •
      ((diamond i).eta ε • ((diamond i).poleUnit : E)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_const,(diamond i).labelled_coarea (fun z => ell^n*L i z)
    (stronglyMeasurable_const.mul (hL i))]

end UV.SectorPlane
