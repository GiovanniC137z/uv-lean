import UV.OpticalEndpointCircleReverse

/-! At a specified interior grid point the two outward chains are conditionally independent, using the same radial kernel in either direction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
attribute [local instance] lawProb
variable {h : ℝ}

def pieces (n m : ℕ) (p : NeutralGrid) : NeutralGrid × NeutralGrid :=
  (fun i=>p (m+(n-i)),fun i=>p (min i m))
theorem pieces_m (n m : ℕ) : Measurable (pieces n m) :=
  (measurable_pi_lambda _ fun _=>measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun _=>measurable_pi_apply _)

theorem pieces_insert (n m : ℕ) (p : NeutralGrid) (s : ℝ) :
    pieces n (m+1) (insert p s)=((pieces n m p).1,insert (pieces n m p).2 s) := by
  apply Prod.ext
  · funext i
    change insert p s (m+1+(n-i))=p (m+(n-i))
    rw [show m+1+(n-i)=m+(n-i)+1 by omega,insert_next]
  · funext i
    cases i with
    | zero => rfl
    | succ i =>
      change insert p s (min (i+1) (m+1))=p (min i m)
      rw [show min (i+1) (m+1)=min i m+1 by omega,insert_next]

theorem arms (hh : 0<h) (n m : ℕ) {f : NeutralGrid × NeutralGrid→ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ p,f (pieces n m p) ∂neutralGridLaw h (n+m)) =
    ∫⁻ r,∫⁻ u,∫⁻ v, f (u,v) ∂run h m r ∂run h n r ∂law := by
  haveI := neutral_ground_kernel_markov hh
  induction m generalizing f with
  | zero =>
    let g (r : ℝ) (p : NeutralGrid) := f (p, fun _=>r)
    have mg : Measurable (Function.uncurry g) :=
      mf.comp (measurable_snd.prodMk (measurable_pi_lambda _ fun _=>measurable_fst))
    have eq (p : NeutralGrid) : pieces n 0 p=(backward n p,fun _=>p 0) := by
      simp [pieces]
      rfl
    simp only [eq,run,Kernel.lintegral_deterministic]
    exact traverse hh n mg
  | succ m ih =>
    let g (p : NeutralGrid × NeutralGrid) :=
      ∫⁻ s,f (p.1,insert p.2 s) ∂neutralGroundKernel h (p.2 0)
    have mg : Measurable g := by
      let K : Kernel (NeutralGrid × NeutralGrid) ℝ := (neutralGroundKernel h).comap
        (fun p=>p.2 0) ((measurable_pi_apply _).comp measurable_snd)
      have mk : Measurable (fun p : (NeutralGrid × NeutralGrid) × ℝ =>
          f (p.1.1,insert p.1.2 p.2)) :=
        mf.comp (measurable_fst.fst.prodMk (insert_m.comp (measurable_fst.snd.prodMk measurable_snd)))
      exact mk.lintegral_kernel_prod_right' (κ:=K)
    have e (p : NeutralGrid) : (pieces n m p).2 0=p 0 := by simp [pieces]
    rw [Nat.add_succ,grid_succ hh _ (show Measurable (fun p=>f (pieces n (m+1) p)) from mf.comp (pieces_m _ _))]
    have a (p : NeutralGrid) :
        (∫⁻ s,f (pieces n (m+1) (insert p s)) ∂neutralGroundKernel h (p 0))=g (pieces n m p) := by
      simp only [g,pieces_insert,e]
    simp_rw [a]
    rw [ih mg]
    exact lintegral_congr fun r=>lintegral_congr fun u=>
      (run_succ hh m r (f:=fun v=>f (u,v)) (mf.comp (measurable_const.prodMk measurable_id))).symm

theorem fork (hh : 0<h) (n m : ℕ) :
    (neutralGridLaw h (n+m)).map (pieces n m) = (run h n ×ₖ run h m) ∘ₘ law := by
  haveI := run_prob hh n
  haveI := run_prob hh m
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf (pieces_m n m),arms hh n m mf,
    Measure.lintegral_bind (run h n ×ₖ run h m).aemeasurable mf.aemeasurable]
  exact lintegral_congr fun r=>(Kernel.lintegral_prod _ _ r mf).symm

end RadialCut

end UV.OpticalMoment
