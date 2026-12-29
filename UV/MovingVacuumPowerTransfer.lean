import UV.MovingVacuumPowerProducts

/-! The onsite-normalized incoming solution has the occupied initial condition. Its finite and limiting vacuum amplitudes, and the graph reference determinant, have one common integrable majorant to every power. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.MovingVacuum

set_option maxHeartbeats 1300000

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge
open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth UV.SeamResummed
open Model Hopping Product
variable (M:Model false)

def ordered (p:M.Path) (k:Site):Prop:=
  let v:=M.field p (fun _=>1) k
  Flow.series M.m v 0=(0,1) ∧
  (∀ t:ℝ,HasDerivAt (Flow.series M.m v)
    (Flow.drive M.m (v t) (Flow.series M.m v t)) t) ∧
  M.factor p (fun _=>1) k=(exp (-(M.m*M.T)):ℂ)*(Flow.series M.m v M.T).2

theorem incoming (p:M.Path) (k:Site):ordered M p k:=by
  have c:Continuous (M.field p (fun _=>1) k):=M.drive_c p (M.charged k) continuous_const
  exact ⟨Flow.series_zero M.m c,Flow.series_deriv M.m c,rfl⟩

def envelope (A:ℝ) (p:M.Path):ℝ:=exp (A*(∫ t in (0:ℝ)..M.T,1+(p.val t)^(-(5/2:ℝ))))

theorem reference_bound {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)
    (N:ℕ):
    ∃ A:ℝ,0<A ∧
    (∀ p:M.Path,M.inside p→(∀ k,ordered M p k) ∧
      (∀ s,‖sectionValue M N p (fun _=>1) s‖≤envelope M A p) ∧
      Tendsto (sectionValue M N p (fun _=>1)) atTop (𝓝 (M.determinant N p (fun _=>1))) ∧
      (M.determinant N p (fun _=>1)).im=0 ∧ 1≤(M.determinant N p (fun _=>1)).re ∧
      ‖M.determinant N p (fun _=>1)‖≤envelope M A p ∧
      0<M.referenceDet b p ∧ ‖M.referenceDet b p‖≤envelope M A p) ∧
    ∀ (j:Gap.Sector) (a:Free j) (f:Hopping.Profile a) (n:ℕ),
      Integrable (fun p=>envelope M A p^n) (f.charged M.ht):=by
  obtain ⟨A,h,q⟩:=joint M b N
  have k (p:M.Path):envelope M A p=exp (A*cost M p):=by rw [envelope,formula]
  refine ⟨A,h,fun p hp=>?_,fun j a f n=>?_⟩
  · obtain ⟨l,g⟩:=q p hp
    obtain ⟨v,_,t,_,z⟩:=g (fun _=>1) continuous_const (fun _=>norm_one)
    obtain ⟨e,r⟩:=M.determinant_real N p hp
    rw [k]
    exact ⟨incoming M p,v,t,e,r,z,l noField 0⟩
  · simp_rw [k]
    exact moments M f h.le n


end UV.OpticalMoment.MovingVacuum
