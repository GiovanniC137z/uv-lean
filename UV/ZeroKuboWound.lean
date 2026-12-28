import UV.ZeroKuboVariations
import UV.ZeroKuboLinkSeries

/-! Both variations of a full periodic spin entry with arbitrary smooth background. In particular, the winding integral is never replaced by its zero image. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R a : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}

theorem wound_estimate (hb : Spaced (frame hr)) (ha : 0<a)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hm : ∀ p,H.A p=F.A p-B.A p)
    (e : ℝ) (o x u y : V) (i j : Fin 4) :
    let K := fun (A : V → V) => endpointSpin (frame hr) a e A (x+y) (u+y) (i,j)
    let p := fun r => pivot R e B.A o r y
    let L := ∑' w : Net (frame hr),liftSize a (path x u w)
    let D := toll B e o x u a y
    let P := Complex.exp (p x-p u)*K G.A-K F.A
    let N := Complex.exp (-p x - -p u)*K H.A-K F.A
    ‖P‖^2≤L*D ∧ ‖N‖^2≤L*D ∧ ‖P+N‖≤D := by
  intro K p L D P N
  let W := Net (frame hr)
  let f (A : V → V) (w : W) := liftedEntry a e A (x+y) (path x u w) i j
  let J (w : W) := e*link R B.A o x u (path x u w) y
  let k (w : W) := liftSize a (path x u w)
  have hf (A : V → V) : HasSum (f A) (K A) := by
    simpa only [f,K,path,add_sub_add_right_eq_sub] using
      endpoint_entry_limit (frame hr) ha e A (x+y) (u+y) i j
  have h₁ : HasSum (fun w => unit (J w)*f F.A w)
      (Complex.exp (p x-p u)*K G.A) := by
    simp only [J,f,entry_plus hp]
    exact (hf G.A).mul_left _
  have h₂ : HasSum (fun w => unit (-J w)*f F.A w)
      (Complex.exp (-p x - -p u)*K H.A) := by
    simp only [J,f,entry_minus hm]
    exact (hf H.A).mul_left _
  have h : Summable k := lift_sum _ ha (u-x)
  exact winding_bounds (k:=k) (J:=J) (f:=f F.A)
    (fun _ => lift_nn ..) (fun _ => lift_entry_le ha ..) h
    (price_sum B e o x u hb ha y) (hf F.A) h₁ h₂

theorem scale_estimate {L D Z r : ℝ} {P N : ℂ}
    (hr : 0≤r) (hd : 0≤D) (hl : r*L≤Z)
    (h : ‖P‖^2≤L*D ∧ ‖N‖^2≤L*D ∧ ‖P+N‖≤D) :
    ‖(r:ℂ)*P‖^2≤Z*(r*D) ∧ ‖(r:ℂ)*N‖^2≤Z*(r*D) ∧
      ‖(r:ℂ)*P+(r:ℂ)*N‖≤r*D := by
  have hh (x : ℂ) (hx : ‖x‖^2≤L*D) : ‖(r:ℂ)*x‖^2≤Z*(r*D) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (mul_nonneg hr hd))
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg r)).trans_eq (by ring)
  refine ⟨hh P h.1,hh N h.2.1,?_⟩
  rw [←mul_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h.2.2 hr

end UV.SlabPhoton.Periodic
