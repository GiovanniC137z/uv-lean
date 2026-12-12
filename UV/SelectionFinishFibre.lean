import UV.SelectionFinish
import UV.NeutralFinishSlab

/-! A fixed electric charge and lifted separation. The Coulomb interaction
and the angular potential enter the same post-hop propagator. The Wilson
insertion and the spatial heat density are on the incoming neutral column. -/
noncomputable section
namespace UV.SeamAngular
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.SeamResummed UV.NeutralTipPair UV.NeutralTipCharge UV.NeutralTipMaxwell UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace
open private UV.OpticalPairVolume.cell_gauss_potential_measurable from UV.NeutralTipCellCoulombForm
open private UV.NeutralTipMaxwell.lattice_coulomb_nonneg from UV.NeutralTipLattice
open private UV.OpticalPairVolume.suffix UV.OpticalPairVolume.suffix_at_zero UV.OpticalPairVolume.suffix_integral
  from UV.NeutralFinishSlab
open private UV.OpticalPairVolume.weighted UV.OpticalPairVolume.cost from UV.TipFinishFibre
open private UV.OpticalPairVolume.complex_multiplier from UV.NeutralFinishLimit

private theorem gauss_continuous (b : CellBasis) (z : Spatial) :
    ContinuousOn (neutralCellGaussPotential b z) (Ioc 0 1) := by
  intro r hr
  let ε := r/2
  have he : 0<ε := half_pos hr.1
  let A := reciprocalCell b
  let w := fun k s => latticeCoulombMode A s z k
  have c (k) : ContinuousOn (w k) (Ici ε) := by
    unfold w latticeCoulombMode latticeWeight
    split <;> fun_prop
  have hu := ((lattice_coulomb_bound A (box_volume_pos b)).choose_spec.2 he z).1
  have up : ContinuousOn (fun s => ∑' k,w k s) (Ici ε) := by
    apply continuousOn_tsum c hu
    intro k s hs
    rw [Real.norm_of_nonneg (UV.NeutralTipMaxwell.lattice_coulomb_nonneg A _ z k)]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (cos_le_one _))
    unfold latticeWeight
    split
    · exact le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (norm_nonneg _))
  exact ((up.continuousAt (Ici_mem_nhds (half_lt_self hr.1))).div_const (boxVolume b)).continuousWithinAt

/-- Combined potential on the pair block. -/
def selectionPairEnergy (V : ℝ→ℝ) (b : CellBasis) (z : Spatial) (e r : ℝ) :=
  V r+e^2*neutralCellGaussPotential b z r

private theorem energy_data {V : ℝ→ℝ} (mV : Measurable V) (pV : ∀ r,0≤V r)
    (b : CellBasis) (z : Spatial) (e : ℝ) :
    Measurable (selectionPairEnergy V b z e) ∧ (∀ r,0≤selectionPairEnergy V b z e r) := by
  refine ⟨mV.add ((UV.OpticalPairVolume.cell_gauss_potential_measurable b z).const_mul _),fun r => ?_⟩
  exact add_nonneg (pV r) (mul_nonneg (sq_nonneg _) (div_nonneg
    (tsum_nonneg (UV.NeutralTipMaxwell.lattice_coulomb_nonneg _ _ _)) (box_volume_pos b).le))

def selectionCount (T s : ℝ) : ℕ→ℕ :=
  if h : 0<T ∧ s∈Ioo 0 T then (selection_mesh h.1 h.2).choose else fun _ => 0

private theorem count_data {T s : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T) :
    (∀ n,selectionCount T s n≤2^n) ∧
      Tendsto (fun n => (selectionCount T s n:ℝ)*(T/2^n)) atTop (𝓝 (T-s)) := by
  unfold selectionCount
  rw [dif_pos ⟨hT,hs⟩]
  exact (selection_mesh hT hs).choose_spec

variable {V : ℝ→ℝ} (mV : Measurable V) (pV : ∀ r,0≤V r)

/-- A finite transfer matrix element, divided by the free neutral
propagation factor on the suffix. The initial segment is neutral. -/
def selectionSlice (b : CellBasis) (κ T s e : ℝ) (x : RadialL2) (z : Spatial) (n : ℕ) : ℂ :=
  let h := T/2^n
  let k := selectionCount T s n
  let data := energy_data mV pV b z e
  (exp (k*h*neutralFrequency^2):ℂ)*
    ⟪neutralEndpointColumn b κ e z,
      ((neutralFriedrichsHeat h*selectionMultiplier _ data.1 data.2 h)^k) x⟫

/-- The limit of the split matrix elements at a fixed physical
displacement. Both costs are evaluated at the same electric charge. -/
private theorem selection_slice_limit (cV : ContinuousOn V (Ioc 0 1))
    {T s κ : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T) (hk : 0<κ) (b : CellBasis) (e : ℝ)
    (x : RadialL2) (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ} (bf : ∀ r,f r∈Icc 0 C)
    (hx : ∀ᵐ r ∂radialMeasure,x r=((r^2*neutralProfile r*f r:ℝ):ℂ)) {z : Spatial} (hz : z≠0) :
    Tendsto (selectionSlice mV pV b κ T s e x z) atTop
      (𝓝 (↑(∫ p,selectionSlabWeight V f s p * UV.OpticalPairVolume.weighted b κ e
        (UV.OpticalPairVolume.suffix hs p) z ∂neutralContinuousRadialLaw hT):ℂ)) := by
  obtain ⟨_,cap⟩ := neutral_endpoint_bound b hk e hz
  have mh : Measurable (neutralEndpointWeight b κ e z) :=
    (neutral_endpoint_measurable b hk e).comp measurable_prodMk_right
  have cv : ContinuousOn (selectionPairEnergy V b z e) (Ioc 0 1) :=
    cV.add (continuousOn_const.mul (gauss_continuous b z))
  have data := energy_data mV pV b z e
  have lim := selection_slab_transfer _ data.1 data.2 _ f mh mf cap bf hT hs cv
    (neutral_endpoint_continuous b hk e z) _ x (neutral_endpoint_column_ae b hk e hz) hx
    _ (count_data hT hs).1 (count_data hT hs).2
  have eq (p : RadialHistory T) (hw : ∀ t∈Icc 0 T,p.val t≤1) :
      neutralEndpointWeight b κ e z (p.val s)*selectionSlabWeight (selectionPairEnergy V b z e) f s p =
        selectionSlabWeight V f s p * UV.OpticalPairVolume.weighted b κ e (UV.OpticalPairVolume.suffix hs p) z := by
    have inside : MapsTo p.val (Icc s T) (Ioc 0 1) := fun t ht =>
      ⟨p.property _ ⟨hs.1.le.trans ht.1,ht.2⟩,hw t ⟨hs.1.le.trans ht.1,ht.2⟩⟩
    have iv := (cV.comp p.val.continuous.continuousOn inside).integrableOn_Icc (μ:=volume) |>.mono_set Ioc_subset_Icc_self
    have ig := ((gauss_continuous b z).comp p.val.continuous.continuousOn inside).integrableOn_Icc (μ:=volume) |>.mono_set Ioc_subset_Icc_self
    simp only [Function.comp_def] at iv ig
    unfold selectionSlabWeight selectionPairEnergy UV.OpticalPairVolume.weighted UV.OpticalPairVolume.cost neutralRadialOccupation
    rw [UV.OpticalPairVolume.suffix_at_zero,UV.OpticalPairVolume.suffix_integral,
      intervalIntegral.integral_of_le hs.2.le,integral_add iv (ig.const_mul (e^2)),integral_const_mul,neg_add,exp_add]
    ring
  have ht : (∫ p,neutralEndpointWeight b κ e z (p.val s)*selectionSlabWeight (selectionPairEnergy V b z e) f s p
      ∂neutralContinuousRadialLaw hT)=(∫ p,selectionSlabWeight V f s p * UV.OpticalPairVolume.weighted b κ e
      (UV.OpticalPairVolume.suffix hs p) z ∂neutralContinuousRadialLaw hT) :=
    integral_congr_ae ((neutral_continuous_radial_wall hT).mono eq)
  rw [←ht]
  exact lim

end UV.SeamAngular
