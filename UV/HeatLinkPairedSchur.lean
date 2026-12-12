import UV.HeatLinkOrdinaryProduct
import UV.HeatLinkMassiveInverse

/-! The plus-slot Schur complement. Here U denotes the mass-scaled
lower hopping block W/m. Work on the two chiral copies of the same
Hilbert space, keeping the signs of the reversed Wilson link. -/
noncomputable section
open Filter UV.SectorPlane UV.HeatLinkMarks
open scoped Topology ComplexInnerProductSpace NNReal
namespace UV.HeatLinkDeterminant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : H →L[ℂ] H)

def gramShift := ContinuousLinearMap.id ℂ H + U.adjoint.comp U

theorem gram_lower (x : H) : ‖x‖ ≤ ‖gramShift U x‖ := by
  have hi : ⟪x,gramShift U x⟫ = (↑(‖x‖^2 + ‖U x‖^2 : ℝ) : ℂ) := by
    change ⟪x,x+U.adjoint (U x)⟫ = _
    rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h := norm_inner_le_norm (𝕜:=ℂ) x (gramShift U x)
  rw [hi,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
  nlinarith [norm_nonneg x,norm_nonneg (gramShift U x),sq_nonneg ‖U x‖]

theorem gram_bijective : Function.Bijective (gramShift U) := by
  have hc : AntilipschitzWith 1 (gramShift U) := (gramShift U).antilipschitz_of_bound
    (fun v => by simpa using gram_lower U v)
  have hs : (gramShift U).adjoint = gramShift U := by
    rw [gramShift,map_add,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hclosed : IsClosed (LinearMap.range (gramShift U) : Set H) :=
    hc.isClosed_range (gramShift U).uniformContinuous
  letI : CompleteSpace (LinearMap.range (gramShift U)) := hclosed.completeSpace_coe
  refine ⟨hc.injective, LinearMap.range_eq_top.mp ?_⟩
  rw [←Submodule.orthogonal_eq_bot_iff,(gramShift U).orthogonal_range,hs]
  exact LinearMap.ker_eq_bot.mpr hc.injective

def gramEquiv := ContinuousLinearEquiv.ofBijective (gramShift U)
  (LinearMap.ker_eq_bot.mpr (gram_bijective U).1) (LinearMap.range_eq_top.mpr (gram_bijective U).2)

def plus (m : ℝ) (x : H) := (m:ℂ) • gramShift U x
def plusInverse (m : ℝ) : H →L[ℂ] H := (m:ℂ)⁻¹ • (gramEquiv U).symm.toContinuousLinearMap
def diracBlock (m : ℝ) (x : H × H) :=
  ((m:ℂ) • (x.1 - U.adjoint x.2), (m:ℂ) • (x.2 + U x.1))
def blockInverse (m : ℝ) (y : H × H) :=
  let x := plusInverse U m (y.1 + U.adjoint y.2)
  (x, (m:ℂ)⁻¹ • y.2 - U x)

variable {m : ℝ} (hm : 0<m)
include hm

theorem plus_inverse (x : H) :
    plusInverse U m (plus U m x) = x ∧ plus U m (plusInverse U m x) = x := by
  have hn := Complex.ofReal_ne_zero.mpr hm.ne'
  change (m:ℂ)⁻¹ • (gramEquiv U).symm ((m:ℂ) • gramEquiv U x) = x ∧
    (m:ℂ) • gramEquiv U ((m:ℂ)⁻¹ • (gramEquiv U).symm x) = x
  rw [map_smul,map_smul,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply,inv_smul_smul₀ hn,smul_inv_smul₀ hn]
  exact ⟨rfl,rfl⟩

theorem block_inverse (w : H × H) :
    blockInverse U m (diracBlock U m w) = w ∧
    diracBlock U m (blockInverse U m w) = w := by
  have hn := Complex.ofReal_ne_zero.mpr hm.ne'
  constructor
  · have ha : (diracBlock U m w).1 + U.adjoint (diracBlock U m w).2 = plus U m w.1 := by
      simp only [diracBlock,plus,gramShift,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,map_smul,map_add,←smul_add]
      congr 1
      abel
    simp only [blockInverse,ha,(plus_inverse U hm _).1]
    simp only [diracBlock,inv_smul_smul₀ hn,add_sub_cancel_right,Prod.mk.eta]
  · let x := plusInverse U m (w.1 + U.adjoint w.2)
    have hx : (m:ℂ) • (x + U.adjoint (U x)) = w.1 + U.adjoint w.2 :=
      (plus_inverse U hm _).2
    change ((m:ℂ) • (x - U.adjoint ((m:ℂ)⁻¹ • w.2 - U x)),
      (m:ℂ) • ((m:ℂ)⁻¹ • w.2 - U x + U x)) = _
    rw [sub_add_cancel,smul_inv_smul₀ hn,map_sub,map_smul,
      show x - ((m:ℂ)⁻¹ • U.adjoint w.2 - U.adjoint (U x)) =
        (x + U.adjoint (U x)) - (m:ℂ)⁻¹ • U.adjoint w.2 by abel,
      smul_sub,hx,smul_inv_smul₀ hn,add_sub_cancel_right]

theorem schur_projection :
    (∀ x : H, (blockInverse U m (x,0)).1 = plusInverse U m x) ∧
      ‖plusInverse U m‖ ≤ m⁻¹ := by
  refine ⟨fun x => by simp [blockInverse],?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h := congrArg norm (plus_inverse U hm x).2
  rw [plus,norm_smul,Complex.norm_real,Real.norm_of_nonneg hm.le] at h
  rw [←h,inv_mul_cancel_left₀ hm.ne']
  exact gram_lower U _

omit hm in
theorem gram_sections {I : Type*} [DecidableEq I] (d : HilbertBasis I ℂ H)
    (hs : Summable (fun i => ‖U (d i)‖^2)) :
    Tendsto (fun s : Finset I => (1 + schurBetween d d s s (U.adjoint.comp U)).det)
      atTop (𝓝 (chiralVacuum (fun i => U (d i)) : ℂ)) := by
  have hh := schur_nuclear_minor_summable (fun i => U (d i)) (fun i => U (d i))
    (by simpa only [←sq] using hs)
  have h := (hh.of_norm.hasSum.comp tendsto_finset_powerset_atTop_atTop)
  rw [←(chiral_vacuum_bounds _ hs).1]
  simp only [schurNuclearDet,inner_neg_left,neg_neg]
  apply h.congr
  intro s
  have he : schurBetween d d s s (U.adjoint.comp U) =
      Matrix.of (fun i j : s => ⟪U (d i),U (d j)⟫) := by
    ext i j
    exact ContinuousLinearMap.adjoint_inner_right U _ _
  rw [he,schur_cut_minor_sum s (fun i j => ⟪U (d i),U (d j)⟫)]
  rfl
omit hm in
/-- Both determinants agree as limits of ordinary sections. The right
side compresses the full Gram operator, without an intermediate cutoff. -/
theorem paired_schur {b : NormalReciprocalBasis} {a m : ℝ} (ha : 0<a) (hpos : 0<m) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hper : LatticePeriodic b A)
    {I J : Type} [DecidableEq I] [DecidableEq J]
    (d : HilbertBasis I ℂ (ChiralSpace b)) (f : HilbertBasis J ℂ (ChiralSpace b)) :
    let L := hopping true b ha e m hA
    let W := hopping false b ha e m hA
    let Z := chiralVacuum (fun i => W (d i))
    Tendsto (fun st : Finset I × Finset J =>
      (Matrix.fromBlocks 1 (schurBetween d f st.1 st.2 L) (schurBetween f d st.2 st.1 W) 1).det)
      atTop (𝓝 (Z:ℂ)) ∧
    Tendsto (fun s : Finset I => (1 + schurBetween d d s s (W.adjoint.comp W)).det)
      atTop (𝓝 (Z:ℂ)) ∧
    (∀ x, (blockInverse W m (x,0)).1 = plusInverse W m x) ∧ ‖plusInverse W m‖ ≤ m⁻¹ := by
  intro L W Z
  exact ⟨(paired_determinant ha hpos e hA hper d f).2.1,
    gram_sections W d (SlabKernel.operator_square_columns _ _ _),schur_projection W hpos⟩
end UV.HeatLinkDeterminant
