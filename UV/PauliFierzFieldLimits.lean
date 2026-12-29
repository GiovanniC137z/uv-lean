import UV.PauliFierzParameters
import UV.PauliFierzVectorLimit

/-! Strong dependence of the two photon operators on boundary data for every common test, including arbitrarily many spectator photons. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable {f:Wave}
theorem ann_cont (i:Fin 3) (h:Test f):
    Continuous (fun y:Slot=>(B.smear y i).down.op h.ket):=by
  obtain ⟨N,a,C,ha,b⟩:=h.2.2
  have m y:Test (ann (B.g y i) f):=h.ann (B.smear y i)
  have u y:Major N a (1*C*oneBudget a) (ann (B.g y i) f):=b.ann (B.g_bd y i) zero_le_one ha
  have eq (y:Slot):(B.smear y i).down.op h.ket=(m y).ket:=(B.smear y i).down.apply h
  simp_rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro w
  refine ket_limit m (m w) ha (.of_forall u) (u w) ?_
  intro z
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun y k=>(B.g y i k:ℂ)*f (k::z))
    (fun k=>1*C*tailWeight a z*exp (-a*freq k))
    (.of_forall fun y=>(h.ann_int (B.smear y i) z).aestronglyMeasurable)
    (.of_forall fun y=>.of_forall (b.ann_bound (B.g_bd y i) zero_le_one z))
    ((photon_decay_int ha).const_mul _) ?_
  exact .of_forall fun k=>((Complex.continuous_ofReal.comp (B.g_cont i k)).mul
    continuous_const).continuousAt

theorem pick_continuous {G:Slot→Place→ℂ} (c:∀ z,Continuous (fun y=>G y z))
    (l:Config):Continuous (fun y=>pick (G y) l):=by
  induction l generalizing G with
  | nil=>exact continuous_const
  | cons k l ih=>
    exact (c (k,l)).add
      (ih (G:=fun y z=>G y (z.1,k::z.2)) (fun _=>c _))

theorem create_cont (i:Fin 3) (h:Test f):
    Continuous (fun y:Slot=>(B.smear y i).up.op h.ket):=by
  obtain ⟨N,a,C,ha,b⟩:=h.2.2
  have m y:Test (create (B.g y i) f):=h.create (B.smear y i)
  have eq (y:Slot):(B.smear y i).up.op h.ket=(m y).ket:=(B.smear y i).up.apply h
  simp_rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro w
  let c:=min a ((w.1:ℝ)/2)
  have hc:0<c:=lt_min ha (half_pos w.1.property)
  have u (y:Slot) (l:c≤y.1):Major (N+1) c ((N+1:ℝ)*(1*C)) (create (B.g y i) f):=
    (b.enlarge le_rfl (min_le_left ..) le_rfl).create zero_le_one (B.g_exp y i l)
  have q:c≤(w.1:ℝ)/2:=min_le_right ..
  apply ket_limit m (m w) hc ((nearby w).mono fun y l=>u y (q.trans l))
    (u w (q.trans (half_lt_self w.1.property).le))
  exact fun z=>(pick_continuous (G:=fun y z=>(B.g y i z.1:ℂ)*f z.2)
    (fun t=>(Complex.continuous_ofReal.comp (B.g_cont i t.1)).mul continuous_const) z).continuousAt

end Charge

end UV.PauliFierz
