import UV.RelativisticFlightExtraction
import UV.RelativisticFlightPacket

/-! Normalize by a deterministic positive scale before taking the product transform. For moving heights the scale grows only polynomially. For visits it is uniform in the mass channel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A]
variable (ρ:ℕ→Measure A) [∀ s,IsFiniteMeasure (ρ s)]
variable {f:A→A} {g:A→ℝ}
open Finset

variable {v:Slot→Stream A→ℝ} {C d:ℝ}

theorem batch_scaled (mp:∀ s,MeasurePreserving f (ρ s) (ρ s)) (z:f 0=0)
    (m:∀ i,Measurable (v i)) (h:OddAt (swapAt f) v) (d1:1≤d)
    (a:∀ j w,|v j w|≤d) (b:∀ j w,(v j w)^2≤g (mark j w))
    (gm:Measurable g) (gp:∀ x,0≤g x) (gi:∀ s,Integrable g (ρ s))
    (cp:0≤C) (cd:C≤d^2) (D:Finset ℕ) (B:(∑ s∈D,∫ x,g x ∂ρ s)≤C):
    (∫⁻ w,ENNReal.ofReal (cosh (batch v D w/d)) ∂process ρ)≤ENNReal.ofReal (1+2*C):=by
  let u:=fun j w=>v j w/d
  let l:=fun x=>g x/d^2
  have dp:0<d:=by linarith
  have om:OddAt (swapAt f) u:=by
    intro i j w
    unfold u
    rw [h i j w]
    split
    · exact neg_div _ _
    · rfl
  have e:(fun w=>batch v D w/d)=batch u D:=by
    funext w
    simp only [batch,segment,u,Finset.sum_div]
  have p:∀ x,0≤l x:=fun x=>div_nonneg (gp x) (sq_nonneg _)
  have c:=batch_cosh ρ mp z (v:=u) (g:=l) (fun j=>(m j).div_const _) om
    (fun i w=>by unfold u;rw [abs_div,abs_of_pos dp];exact (div_le_one dp).mpr (a i w))
    (fun i w=>by unfold u l;rw [div_pow];exact div_le_div_of_nonneg_right (b i w) (sq_nonneg d))
    (gm.div_const _) p (fun s=>(gi s).div_const _) D
  have t:C/d^2≤1:=(div_le_one (by positivity)).mpr cd
  have r:C/d^2≤C:=div_le_self cp (one_le_pow₀ d1)
  have y:0≤C/d^2:=by positivity
  have q:=Real.abs_exp_sub_one_le (x:=C/d^2) (by rwa [abs_of_nonneg y])
  rw [abs_of_nonneg y] at q
  have ec:exp (C/d^2)≤1+2*C:=by linarith [(abs_le.mp q).2]
  rw [show (fun w=>ENNReal.ofReal (cosh (batch v D w/d)))=
    (fun w=>ENNReal.ofReal (cosh (batch u D w))) from congrArg
      (fun F:Stream A→ℝ=>fun w=>ENNReal.ofReal (cosh (F w))) e]
  refine c.trans (ENNReal.ofReal_le_ofReal (le_trans (exp_le_exp.mpr ?_) ec))
  unfold l
  simp_rw [integral_div,←Finset.sum_div]
  exact div_le_div_of_nonneg_right B (sq_nonneg _)


end UV.Flight
