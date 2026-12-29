import UV.OpticalEndpointFormTests

/-! The radial Hilbert norm uses f(r) dr. Multiplication by its square root puts this space in the ordinary unweighted L² chart. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}


structure Chart where
  f:ℝ→ℝ
  m:Measurable f
  c:ContDiffOn ℝ ∞ f interval
  lo:ℝ
  hi:ℝ
  lp:0<lo
  hp:0<hi
  lower:∀ r∈interval,lo*r^4≤f r
  upper:∀ r∈interval,f r≤hi*r^4

def quartic : Chart where
  f r:=r^4
  m:=by fun_prop
  c:=by fun_prop
  lo:=1
  hi:=1
  lp:=zero_lt_one
  hp:=zero_lt_one
  lower:=fun _ _=>by simp
  upper:=fun _ _=>by simp

theorem radial_ae:∀ᵐ r ∂dr,r∈interval:=ae_restrict_mem measurableSet_Ioo

namespace Chart
variable (d:Chart)
theorem pos {r:ℝ} (h:r∈interval):0<d.f r:=
  (mul_pos d.lp (pow_pos h.1 _)).trans_le (d.lower r h)
theorem cap {r:ℝ} (h:r∈interval):d.f r≤d.hi:=
  (d.upper r h).trans (mul_le_of_le_one_right d.hp.le (pow_le_one₀ h.1.le h.2.le))

theorem root_mem:MemLp (fun r=>√(d.f r)) ⊤ dr:=by
  refine MemLp.of_bound d.m.sqrt.aestronglyMeasurable (√d.hi) ?_
  filter_upwards [radial_ae] with r h
  rw [Real.norm_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_sqrt (d.cap h)

variable (π₀)
def field (x:C V) (r:ℝ):=√(d.f r) • wave π₀ x r
theorem field_mem (x:C V):MemLp (d.field π₀ x) 2 dr:=by
  have a:HasCompactSupport (wave π₀ x):=isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) ((wave_support π₀ x).trans Ioo_subset_Icc_self)
  have h:MemLp (wave π₀ x) 2 dr:=(wave_smooth π₀ x).continuous.memLp_of_hasCompactSupport a
  exact h.smul (𝕜:=ℝ) (r:=2) d.root_mem

abbrev Space (S:Type) [NormedAddCommGroup S]:= Lp S 2 dr

def lift : C V→ₗ[ℂ] Space S where
  toFun x:=(d.field_mem π₀ x).toLp _
  map_add' x y:=by
    apply Lp.ext
    filter_upwards [(d.field_mem π₀ (x+y)).coeFn_toLp,
      Lp.coeFn_add ((d.field_mem π₀ x).toLp _) ((d.field_mem π₀ y).toLp _),
      (d.field_mem π₀ x).coeFn_toLp,(d.field_mem π₀ y).coeFn_toLp] with r e a b c
    simp only [e,a,Pi.add_apply,b,c,field,wave,Submodule.coe_add,map_add,smul_add]
  map_smul' a x:=by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(d.field_mem π₀ (a • x)).coeFn_toLp,
      Lp.coeFn_smul a ((d.field_mem π₀ x).toLp _),(d.field_mem π₀ x).coeFn_toLp] with r e b c
    simp only [e,b,Pi.smul_apply,c,field,wave,Submodule.coe_smul_of_tower,map_smul]
    exact smul_comm ..

theorem lift_rep (x:C V):⇑(d.lift π₀ x)=ᵐ[dr] d.field π₀ x:=
  (d.field_mem π₀ x).coeFn_toLp
end Chart

end UV.WilsonForm
