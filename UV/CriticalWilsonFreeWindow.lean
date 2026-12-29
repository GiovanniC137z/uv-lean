import UV.CriticalWilsonGraphSeries
import UV.HeatLinkSourceResults

/-! Recover the complete spin determinant at zero charge from exactly the same sections and identify it with the tilt of the ground distribution. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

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
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (t:DepthPoint)
open UV.HeatLinkMarks.ElectricOrders

theorem free_limit:
    Tendsto (fun q=>freeScalar B.D q B.m (B.σ t)) atTop
      (𝓝 (exp (powerLog B.D.reciprocal B.m B.α t):ℂ)):=by
  have e:powerLog B.D.reciprocal B.m B.α t=freeLog B.D.reciprocal B.m (B.σ t):=by
    rw [powerLog,radialVacuumLog_eq _ B.hm zero_lt_one (rpow_pos_of_pos t.property.1 _),one_mul]
    rfl
  rw [e]
  have k:=(CellSpectrum.momentum B.D).hasProd_iff.mpr
    (full_spin_product B.D.reciprocal B.hm (B.pos t))
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp k).congr'
  refine .of_forall fun q=>?_
  change ((∏ k∈q,((1+‖B.D.mom k‖^2/B.m^2*exp (-2*(B.σ t)^2*‖B.D.mom k‖^2))^2)):ℝ)
    = (freeScalar B.D q B.m (B.σ t):ℂ)
  rw [freeScalar,finite_free_det _ B.hm]
  simp only [Complex.ofReal_prod,carriers,CellSpectrum.momentum_value]
  rw [←Finset.prod_coe_sort]

theorem free_box (q:Finset TorusMode) (S:Finset MeanZeroMode) (X:Sample):
    response (B.boxSource (l:=0) Fin.elim0 Fin.elim0 t (spinBox q)
      (truncate (symmetricModes S) X)) 0=freeScalar B.D q B.m (B.σ t):=by
  let F:=B.held t (truncate (symmetricModes S) X)
  have p:spinMatrix B.D q (B.pos t) F B.m 0=(B.m:ℂ)⁻¹ • freeBlock B.m (B.σ t) (carriers B.D q):=by
    ext i j
    exact spin_initial B.D q (B.pos t) F _ _ _ (B.characters t S X) B.hm i j
  simp only [response,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    boxSource,Function.comp_apply]
  rw [spin_reindex B.D q (B.pos t) F (B.per t _) (n:=0) Fin.elim0 Fin.elim0 B.m 0,p,
    show -spinBorderRows B.D q (n:=0) Fin.elim0 = 0 from Subsingleton.elim _ _,
    Matrix.det_fromBlocks_zero₂₁,show (0:Matrix (Fin 0) (Fin 0) ℂ)=1 from Subsingleton.elim _ _,
    Matrix.det_one,mul_one]
  rfl

theorem free_val (X:Sample):
    B.det t X 0=exp (powerLog B.D.reciprocal B.m B.α t):=by
  have e (q):response (B.boxSource (l:=0) Fin.elim0 Fin.elim0 t (spinBox q) X) 0=
      freeScalar B.D q B.m (B.σ t):=by
    apply tendsto_nhds_unique
      ((B.box_truncate (l:=0) Fin.elim0 Fin.elim0 t (spinBox q) 0 X).comp symmetric_cofinal)
    exact tendsto_const_nhds.congr' (.of_forall fun S=>(B.free_box t q S X).symm)
  have d:=(B.box_charged (l:=0) Fin.elim0 Fin.elim0 t 0 X).comp spin_exhaust
  have j:=tendsto_nhds_unique d ((B.free_limit t).congr' (.of_forall fun q=>(e q).symm))
  simpa only [response,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,B.raw_empty,
    Complex.ofReal_inj] using j

end Chords
end UV.CriticalWilson
