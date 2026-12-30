import UV.CriticalWilsonJointCircle
import UV.CriticalWilsonJointGraphs
import UV.CriticalWilsonFreeWindow

/-! For an arbitrary finite spin set the regularized determinant at zero charge reduces to the unperturbed product over the retained torus modes, and every omitted factor is at least one. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Chords

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable (t : DepthPoint) {J : Sample → ℂ}

def freeFactor (k : TorusMode) :=
  (1+‖B.D.mom k‖^2/B.m^2*exp (-2*(B.σ t)^2*‖B.D.mom k‖^2))^2

theorem freeFactor_one (k : TorusMode) : 1 ≤ B.freeFactor t k :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem free_product (q : Finset TorusMode) :
    freeScalar B.D q B.m (B.σ t) = (↑(∏ k ∈ q, B.freeFactor t k):ℂ) := by
  rw [freeScalar,finite_free_det _ B.hm]
  simp only [freeFactor,Complex.ofReal_prod,carriers,CellSpectrum.momentum_value]
  symm
  rw [←Finset.prod_coe_sort]

theorem free_price (q : Finset TorusMode) :
    ‖freeScalar B.D q B.m (B.σ t)‖ ≤ B.det t 0 0 := by
  have hm : Monotone (fun q => ∏ k ∈ q, B.freeFactor t k) := by
    intro r s hrs
    change (∏ k ∈ r, B.freeFactor t k) ≤ ∏ k ∈ s, B.freeFactor t k
    rw [←Finset.prod_sdiff hrs]
    apply le_mul_of_one_le_left (Finset.prod_nonneg fun k _ => zero_le_one.trans (B.freeFactor_one t k))
    simpa using (Finset.prod_le_prod (s:=s \ r) (fun _ _ => zero_le_one)
      (fun k _ => B.freeFactor_one t k))
  have hp (r : Finset TorusMode) : ‖freeScalar B.D r B.m (B.σ t)‖ =
      ∏ k ∈ r, B.freeFactor t k := by
    rw [B.free_product,Complex.norm_real,Real.norm_of_nonneg]
    exact Finset.prod_nonneg fun i _ => zero_le_one.trans (B.freeFactor_one t i)
  have ht := (B.free_limit t).norm
  rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,←B.free_val t 0] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop q] with r hr
  rw [hp,hp]
  exact hm hr

def initial (X : Sample) := (jetTable B.D.basis (B.pos t) (B.held t X)
  (spinBasis B.D 4) B.m 0 0).2

theorem initial_skew (X : Sample) (q : Finset WholeIndex) :
    (hsSection q (B.initial t X))ᴴ = -hsSection q (B.initial t X) := by
  ext i j
  change conj (matrixEntry (B.initial t X) j.val i.val) =
    -matrixEntry (B.initial t X) i.val j.val
  let U := (B.m:ℂ)⁻¹ • fullHop B.D.basis (B.pos t) 0 (B.held t X).ha
  have hu : U.adjoint = -U := scaled_skew _ (full_skew (B.pos t) _ _ (B.per t X))
  rw [initial,table_read,table_read,inner_conj_symm]
  change ⟪U (spinBasis B.D 4 i.val),spinBasis B.D 4 j.val⟫ =
    -⟪spinBasis B.D 4 i.val,U (spinBasis B.D 4 j.val)⟫
  rw [←ContinuousLinearMap.adjoint_inner_right,hu,ContinuousLinearMap.neg_apply,inner_neg_right]

theorem initial_value (X : Sample) (q : Finset TorusMode) :
    regularizedDet (hsSection (spinBox q) (B.initial t X)) = freeScalar B.D q B.m (B.σ t) := by
  have e : response (B.boxSource (l:=0) Fin.elim0 Fin.elim0 t (spinBox q) X) 0 =
      freeScalar B.D q B.m (B.σ t) := by
    apply tendsto_nhds_unique
      ((B.box_truncate (l:=0) Fin.elim0 Fin.elim0 t (spinBox q) 0 X).comp symmetric_cofinal)
    exact tendsto_const_nhds.congr' (.of_forall fun S => (B.free_box t q S X).symm)
  have hd : (hsSection (spinBox q) (B.initial t X)).trace = 0 := by
    simp [Matrix.trace,Matrix.diag,hsSection,fourierSection,initial,
      zero_diagonal B.D (B.pos t) (B.held t X) (B.per t X)]
  rw [regularizedDet,hd,neg_zero,Complex.exp_zero,mul_one]
  simp only [response,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    boxSource,Function.comp_apply] at e
  rw [cut_determinant B.D (B.pos t) (B.held t X) (B.per t X),
    show -leftTest (spinBasis B.D 4) (spinBox q) (J:=Fin 0) Fin.elim0 = 0
      from Subsingleton.elim _ _,Matrix.det_fromBlocks_zero₂₁,
    show (0:Matrix (Fin 0) (Fin 0) ℂ)=1 from Subsingleton.elim _ _,Matrix.det_one,mul_one] at e
  exact e

end UV.CriticalWilson.Chords
