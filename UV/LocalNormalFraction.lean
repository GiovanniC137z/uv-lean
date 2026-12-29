import UV.LocalNormalRooted

/-! Fraction of allowed root translations. Pointwise convergence for all fixed relative configurations in dilated open regions, including cubes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
open scoped Pointwise
variable {D:Set S}

def kept (D:Set S) (x:Rel) (c:S):Prop:=∀ i:V,c+anchor x i∈D

open scoped Classical in
def testRoot (D:Set S) (x:Rel) (c:S):ℝ:=if kept D x c then 1 else 0

theorem root_joint (o:IsOpen D):
    Measurable (fun z:Rel × S=>testRoot D z.1 z.2):=by
  have a (i:V):Measurable (fun z:Rel × S=>z.2+anchor z.1 i):=
    measurable_snd.add (((measurable_pi_iff.mp anchor_m) i).comp measurable_fst)
  have h:MeasurableSet {z:Rel × S|kept D z.1 z.2}:=by
    simp only [kept,setOf_forall]
    exact MeasurableSet.iInter fun i=>(a i) o.measurableSet
  exact Measurable.ite h measurable_const measurable_const

theorem root_bound (D:Set S) (x:Rel) (c:S):0≤testRoot D x c ∧ testRoot D x c≤1:=by
  unfold testRoot;split <;> simp

theorem root_eventual (o:IsOpen D) (x:Rel) {c:S} (a:c∈D):
    ∀ᶠ R:ℝ in atTop,testRoot (R • D) x (R • c)=1:=by
  have h (i:V):∀ᶠ R:ℝ in atTop,c+(R⁻¹) • anchor x i∈D:=by
    have w:Tendsto (fun R:ℝ=>c+(R⁻¹) • anchor x i) atTop (𝓝 c):=by
      simpa using (tendsto_const_nhds (x:=c)).add
        ((tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (tendsto_const_nhds (x:=anchor x i)))
    exact w.eventually (o.mem_nhds a)
  filter_upwards [eventually_all.mpr h,eventually_gt_atTop (0:ℝ)] with R b p
  apply if_pos
  intro i
  exact ⟨_,b i,by simp [smul_add,smul_smul,p.ne']⟩

def fraction (D:Set S) (x:Rel):ℝ:=(volume.real D)⁻¹*(∫ c in D,testRoot D x c)

theorem fraction_m (o:IsOpen D):Measurable (fraction (n:=n) D):=
  measurable_const.mul ((root_joint (n:=n) o).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict D)).measurable

theorem fraction_pos (D:Set S) (x:Rel):0≤fraction D x:=
  mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg (fun c=>(root_bound D x c).1))


end UV.LocalNormal
