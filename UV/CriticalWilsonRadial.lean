import UV.CriticalWilsonPaid
import UV.ChordChargeExpansion
import UV.HeatLinkBackgroundDepth

/-! Ground-state data in the nonzero angular sector and the exact volume coefficient. The common law is source-independent and is normalized just once. -/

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
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)

structure Ground where
  d : ℝ
  hd : 1<d
  j : ℝ
  hj : j≠0
  E : ℝ
  u : ℝ→ℝ
  g : ℝ→ℝ
  cont : ContinuousOn u (Icc 0 1)
  tip : u 0=0
  interior : ∀ r∈Ioo 0 1,0<u r
  first : ∀ r∈Ioo 0 1,HasDerivAt u (g r) r
  second : ∀ r∈Ioo 0 1,HasDerivAt g ((potential d |j| r-E)*u r) r
  norm : (∫ r in Ioc (0:ℝ) 1,u r^2)=1

variable (G:Ground)
def Ground.p (G:Ground):=G.d-1
def Ground.Aj (G:Ground):=2*|G.j|/G.p
def Ground.rho (G:Ground) (t:DepthPoint):=G.u t.val^2

theorem Ground.mass (G:Ground):(∫ t:DepthPoint,G.rho t)=1:=
  (integral_subtype measurableSet_Ioc (fun r=>G.u r^2)).trans G.norm

theorem Ground.continuous (G:Ground):Continuous G.rho:=
  (continuousOn_iff_continuous_restrict.mp (G.cont.mono Ioc_subset_Icc_self)).pow 2

theorem Ground.integrable (G:Ground):Integrable G.rho volume:=
  .of_integral_ne_zero (by rw [G.mass];norm_num)

def BV:=boxVolume B.D/(32*π^2*B.m^2)
def Admitted:=3*B.α<G.p ∨ (G.p=3*B.α ∧ B.BV≤G.Aj)
def Strict:=3*B.α<G.p ∨ (G.p=3*B.α ∧ B.BV<G.Aj)
def Matched:=G.p=3*B.α ∧ B.BV=G.Aj
def Absorbs (z:ℝ):Prop:=
  ∃ M:ℝ,0≤M ∧ ∀ t:DepthPoint,G.rho t*B.bill t≤M*t.val^z

theorem coefficient:B.BV=mainScale B.D B.m/2:=by rw [BV,mainScale];ring
theorem bv_pos:0<B.BV:=by rw [B.coefficient];exact half_pos (scale_pos _ _ B.hm)

theorem radial_bound {R:ℝ} (p:0≤R) (h:3*B.α<G.p ∨ (G.p=3*B.α ∧ R≤G.Aj)):
    ∃ K:ℝ,0<K ∧ ∀ t:DepthPoint,
      G.rho t*exp (R*t.val^(-(3*B.α)))≤K*t.val^G.d:=by
  obtain ⟨K,k,b,_⟩:=background_radial_cap (α:=B.α) G.hd (abs_pos.mpr G.hj)
    G.u G.g G.cont G.tip G.interior G.first G.second p (le_refl (0:ℝ)) zero_lt_one h
  exact ⟨K,k,fun t=>by simpa only [backgroundCap,zero_mul,add_zero,mul_one] using b _ t.property⟩

theorem at_threshold (a:B.Admitted G):B.Absorbs G G.d:=by
  obtain ⟨K,p,h⟩:=B.radial_bound G B.bv_pos.le a
  exact ⟨K,p.le,fun t=>by rw [bill,←B.coefficient];exact h t⟩

theorem strict (a:B.Strict G) (z:ℝ):B.Absorbs G z:=by
  obtain ⟨R,r,h⟩:∃ R:ℝ,B.BV<R ∧ (3*B.α<G.p ∨ (G.p=3*B.α ∧ R≤G.Aj)):=by
    rcases a with x|⟨x,y⟩
    · exact ⟨B.BV+1,by linarith,Or.inl x⟩
    exact ⟨G.Aj,y,Or.inr ⟨x,le_rfl⟩⟩
  obtain ⟨K,p,k⟩:=B.radial_bound G (B.bv_pos.trans r).le h
  obtain ⟨C,c,l⟩:=charge_exponential_power (z-G.d) (sub_pos.mpr r) (mul_pos (by norm_num : (0:ℝ)<3) B.hα)
  refine ⟨K*C,by positivity,fun t=>?_⟩
  have u:=t.property.1
  have d:=mul_le_mul (k t) (l _ t.property) (exp_pos _).le (by positivity)
  rw [mul_assoc (G.rho _),←exp_add,show R*t.val^(-(3*B.α))+ -((R-B.BV)*t.val^(-(3*B.α)))=
    B.BV*t.val^(-(3*B.α)) by ring,mul_mul_mul_comm K,←rpow_add u,show G.d+(z-G.d)=z by ring] at d
  rw [bill,←B.coefficient]
  exact d

end Chords
end UV.CriticalWilson
