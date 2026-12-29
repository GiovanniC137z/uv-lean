import UV.MagneticConversionTranslations
import UV.MagneticConversionFloor
import UV.MagneticConversionPowers

/-! No nonzero energy spectral mass below a momentum cut. Exterior wave packets can have arbitrary photon and matter number, and the joint exclusion holds down to the cone boundary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {F:Free μ}
namespace Interaction
variable (B:Interaction F Y)
local notation "W" => WithLp 2 (X × WithLp 2 (X × Y))
open ContinuousLinearMap UV.PauliFierz.Spectral


theorem preserves {v:X} {t:ℝ} (k:F.Outside v t): F.Outside (B.R v) t:=
  F.preserve B.symm B.commute (measurableSet_lt measurable_norm measurable_const) k

theorem local_inverse {t:ℝ} (p:0≤t) {v:X} (k:F.Outside v t):
    ‖(1+t) • B.R v‖≤‖v‖:=by
  obtain ⟨z,y,r,_,e⟩:=B.exact_value (B.recover v)
  have q:=F.kinetic r (B.preserves k)
  have e1:⟪B.R v,B.R v⟫.re=‖B.R v‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) (B.R v)).symm
  rw [inner_sub_right,Complex.sub_re,e1] at e
  rw [norm_smul,Real.norm_of_nonneg (by linarith : 0≤1+t)]
  by_cases a:‖B.R v‖=0
  · rw [a,mul_zero];exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm a))
  have s:=(Complex.re_le_norm ⟪B.R v,v⟫).trans (norm_inner_le_norm ..)
  linarith [sq_nonneg ‖y‖]

theorem scale {t:ℝ} (p:0≤t) {v:X} (k:F.Outside v t) (n:ℕ):
    F.Outside ((((1+t) • B.R)^n) v) t ∧ ‖(((1+t) • B.R)^n) v‖≤‖v‖:=by
  induction n with
  | zero=>simpa using k
  | succ n ih=>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply]
    exact ⟨F.outside_smul (B.preserves ih.1) _,(B.local_inverse p ih.1).trans ih.2⟩

def energy (v:X):Measure ℝ:=Measure.map (fun x:↥(spectrum ℝ B.R)=>x.val⁻¹-1) (law B.symm v)

theorem cone {t:ℝ} (p:0≤t) {v:X} (k:F.Outside v t):
    ∀ᵐ e ∂B.energy v,t≤e:=by
  apply ae_map_iff (by fun_prop : AEMeasurable
    (fun x:↥(spectrum ℝ B.R)=>x.val⁻¹-1) (law B.symm v)) measurableSet_Ici |>.mpr
  filter_upwards [law_away B.symm v B.R_dense,scaled_support B.symm v (1+t) (fun n=>(B.scale p k n).2)]
    with x hx b
  have a:=lt_of_le_of_ne (sp_nn B.pos x.property) (Ne.symm hx)
  rw [le_sub_iff_add_le,add_comm,←one_div,le_div_iff₀ a]
  exact b

theorem energy_mass (v:X): (B.energy v).real univ=‖v‖^2:=by
  have a:=int_law B.symm v (show ContinuousOn (fun _:ℝ=>(1:ℝ)) _ from continuousOn_const)
  have e1:⟪v,v⟫.re=‖v‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  rw [integral_const,smul_eq_mul,mul_one,cfc_const_one ℝ B.R B.symm,
    ContinuousLinearMap.one_apply,e1] at a
  rw [Measure.real,energy,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  exact a


end Interaction
end UV.Conversion
