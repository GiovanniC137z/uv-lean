import UV.WilsonChargePreparedProbeOrders
import Mathlib.Analysis.Calculus.Taylor

/-! Finite real Taylor polynomials with the usual factorial normalization.
The asymptotic statements hold separately for each order. -/
noncomputable section
namespace UV.WilsonCharge
open Set Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology Asymptotics

private theorem scalar_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (sf : ContDiff ℝ (⊤:ℕ∞) f) (a : ℕ→E) (eq : ∀ k,iteratedDeriv k f 0=a k) (n : ℕ) :
    (fun e => f e-∑ k ∈ range (n+1),((k.factorial:ℝ)⁻¹*e^k) • a k) =o[𝓝 0] fun e : ℝ => e^n := by
  have H := taylor_isLittleO (f:=f) (n:=n) (s:=univ) convex_univ (mem_univ (0:ℝ)) ((contDiff_infty.mp sf n).contDiffOn)
  simpa only [nhdsWithin_univ,taylor_within_apply,sub_zero,iteratedDerivWithin_univ,eq] using H

/-- The Taylor polynomial of the physical compact vacuum determinant at a
fixed sample, with an actual Peano remainder for real charge at every order. -/
theorem physical_weight_taylor {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)
    {X : Fin 4→Bool→Torus→ℝ} (mx : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (k : ℕ),MemLp (fun x => |X j b x|^k) 2 normalizedTorusVolume)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j))) (n : ℕ) :
    let a := fun k => (wilsonZeroPhotonWeight m w h:ℂ)* ∑ c : OrderedFinpartition k,
      ∏ j,connectedElectricJet hm hw h hh mx mom (c.partSize j)
    (fun e => chargeWeight m w 1 h mx mom e-∑ k ∈ range (n+1),((k.factorial:ℝ)⁻¹*e^k) • a k)
      =o[𝓝 0] fun e : ℝ => e^n := by
  intro a
  exact scalar_taylor _ (all_sample_charge_orders m w 1 h mx mom).1 a (physical_electric_weight_orders hm hw h hh mx mom rev) n

/-- For a positive common partition, substituting the normalized electric
orders yields the Taylor polynomial and a little-o remainder at zero. -/
theorem normalized_electric_taylor (A : ℝ→ℂ) (P : ℝ→ℝ) (sa : ContDiff ℝ (⊤:ℕ∞) A)
    (sp : ContDiff ℝ (⊤:ℕ∞) P) (pos : ∀ e,0<P e) (n : ℕ) :
    let a := normalizedElectricOrder (fun j => iteratedDeriv j A 0) (fun j => iteratedDeriv j P 0)
    (fun e => A e/(P e:ℂ)-∑ k ∈ range (n+1),((k.factorial:ℝ)⁻¹*e^k) • a k) =o[𝓝 0] fun e : ℝ => e^n := by
  intro a
  have smooth : ContDiff ℝ (⊤:ℕ∞) (fun e => A e/(P e:ℂ)) := by
    simpa only [div_eq_mul_inv] using sa.mul ((Complex.ofRealCLM.contDiff.comp sp).inv (fun e => Complex.ofReal_ne_zero.mpr (pos e).ne'))
  exact scalar_taylor _ smooth a
    (fun k => normalized_electric_response A P sa sp pos k 0) n
end UV.WilsonCharge
