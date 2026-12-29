import UV.RelativisticFlightLaw

/-! Characteristic waves of the actual flight. The time test may include negative signs, overlapping intervals or a whole family of photon momenta. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def Test (Q:ℝ→S):Prop:=Measurable Q ∧ ∃ R:ℝ,∀ t,‖Q t‖≤R
variable {Q H:ℝ→S}
theorem Test.add (a:Test Q) (b:Test H):Test (fun t=>Q t+H t):=by
  obtain ⟨q,c,x⟩:=a
  obtain ⟨h,d,y⟩:=b
  exact ⟨q.add h,c+d,fun t=>(norm_add_le ..).trans (add_le_add (x t) (y t))⟩
theorem Test.neg (a:Test Q):Test (fun t=> -Q t):=by
  obtain ⟨q,c,x⟩:=a
  exact ⟨q.neg,c,fun t=>by rw [norm_neg];exact x _⟩
theorem Test.sum (hm:0<m) (T:ℝ) (a:Test Q):
    ∀ᵐ w ∂law m T,Summable fun s=>segment (impulse Q) s w:=
  let ⟨q,_,b⟩:=a
  impulse_ae hm T q b

def echo (Q:ℝ→S) (w:Track):=cis (packet (impulse Q) w)
theorem echo_m (a:Test Q):Measurable (echo Q):=
  cis_ct.measurable.comp (series_m (segment_m (impulse_m a.1)))

theorem echo_mul (hm:0<m) (T:ℝ) (a:Test Q) (b:Test H):
    (fun w=>echo Q w*echo H w)=ᵐ[law m T] echo (fun t=>Q t+H t):=by
  filter_upwards [a.sum hm T,b.sum hm T] with w h k
  unfold echo packet
  rw [←cis_add,←h.tsum_add k]
  simp only [segment,impulse,inner_add_right,Finset.sum_add_distrib]

theorem echo_conj (Q:ℝ→S) (w:Track):conj (echo Q w)=echo (fun t=> -Q t) w:=by
  unfold echo packet
  simp only [←cis_neg,segment,impulse,inner_neg_right,Finset.sum_neg_distrib,tsum_neg]

theorem exposure (hm:0<m) (T:ℝ) (a:Test Q):Integrable (fun t=>psi m ‖Q t‖) (slab T):=by
  obtain ⟨q,c,x⟩:=a
  exact (integrable_const c).mono' (by unfold psi energy;fun_prop) (.of_forall fun t=>by
    rw [Real.norm_of_nonneg (psi_pos _ _)];exact (psi_bound hm (norm_nonneg _)).trans (x t))

theorem split_characteristic (hm:0<m) (T:ℝ) (a:Test Q) (b:Test H)
    (disjoint:∀ t,Q t=0 ∨ H t=0):
    (∫ w,echo Q w*echo H w ∂law m T)=
    (∫ w,echo Q w ∂law m T)*(∫ w,echo H w ∂law m T):=by
  have e: (fun t=>psi m ‖Q t+H t‖)=(fun t=>psi m ‖Q t‖+psi m ‖H t‖):=by
    funext t
    rcases disjoint t with h|h <;> simp [h,psi_zero hm]
  have i:=exposure hm T a
  have j:=exposure hm T b
  rw [integral_congr_ae (echo_mul hm T a b)]
  have c:=a.add b
  obtain ⟨x,_,u⟩:=a
  obtain ⟨y,_,v⟩:=b
  obtain ⟨z,_,l⟩:=c
  unfold echo
  rw [characteristic hm T z l,characteristic hm T x u,characteristic hm T y v,e,integral_add i j,
    Complex.ofReal_add,neg_add,Complex.exp_add]


end UV.Flight
