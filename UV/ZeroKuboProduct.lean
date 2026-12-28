import UV.ZeroKuboCovariance

/-! Pullback to an arbitrary finite set of independent modes. Coordinates with a vanishing projected interaction also stay in the probability measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory
variable {I : Type} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def white (I : Type) : Measure (I → ℝ) := Measure.infinitePi (fun _ : I => gaussianReal 0 1)

instance (I : Type) : IsProbabilityMeasure (white I) := by unfold white; infer_instance

def iid (I : Type) [Fintype I] : Measure (I → ℝ) := Measure.pi (fun _ : I => gaussianReal 0 1)

theorem restriction (s : Finset I) : MeasurePreserving s.restrict (white I) (iid s) :=
  ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩

variable [Fintype I]

def relabel {J : Type} (e : I ≃ J) (x : I → ℝ) : J → ℝ := fun j => x (e.symm j)

theorem relabel_preserving {J : Type} [Fintype J] (e : I ≃ J) :
    MeasurePreserving (relabel e) (iid I) (iid J) := by
  have h := measurePreserving_piCongrLeft (fun _ : J => gaussianReal 0 1) e
  have he : relabel e = ⇑(MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e) := by
    funext x j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [relabel,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  rw [he]
  exact h

def pairing (u x : I → ℝ) := ∑ i,u i*x i
def power (u : I → ℝ) := ∑ i,u i^2

def Between (δ M v : ℝ) := M/(1+δ)≤v ∧ (δ<1 → v≤M/(1-δ))

theorem finite_comparison {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (iid I))
    {V : (I → ℝ) → ℝ} (hc : Continuous V) (hb : ∃ C : ℝ,∀ x,V x≤C)
    {δ : ℝ} (hd : 0≤δ)
    (hv : ∀ x h, |V (x+h)+V (x-h)-2*V x|≤δ*power h) (u : I → ℝ) :
    Between δ (power u) (variance μ (fun z => Real.exp (V (X z))) (fun z => pairing u (X z))) := by
  let e := Fintype.equivFin I
  let T := relabel e.symm
  have ht : Continuous T := continuous_pi fun i => continuous_apply _
  have he (x : I → ℝ) : T (relabel e x)=x := by ext i; simp [T,relabel]
  have hr (x : Cube (Fintype.card I)) : power (T x)=quad x :=
    e.sum_comp (fun i => x i ^ 2)
  have h : BoundedLog (V ∘ T) :=
    ⟨hc.comp ht,hb.imp fun _ h x => h (T x)⟩
  have hq : Curvature (V ∘ T) δ := fun x y => by
    rw [←hr]
    exact hv (T x) (T y)
  have ha := projected_comparison ((relabel_preserving e).comp hx) h (relabel e u) hq hd
  have hu : quad (relabel e u)=power u := by rw [←hr,he]
  have hp (x : I → ℝ) : probe (relabel e u) (relabel e x) = pairing u x :=
    e.symm.sum_comp (fun i => u i*x i)
  simpa only [Between,Function.comp_apply,he,hu,hp] using ha

end UV.SlabPhoton
