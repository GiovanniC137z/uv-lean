import UV.ZeroBoxModes
import UV.ZeroBoxContinuous

/-! Close the zero-frequency scalar case by continuity in its own incident geometric-time component. A transverse end uses the full sector-plane radius, a temporal end only the spatial norm. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

inductive Role
  | free
  | transverse
  | temporal

def Role.price : Role → V → ℝ
  | .free,_ => 1
  | .transverse,q => min 1 (transverseRadius q)
  | .temporal,q => min 1 ‖point q‖

theorem Role.nonneg (l : Role) (p : V) : 0≤l.price p := by
  cases l <;> simp only [price,transverseRadius] <;> positivity

def role (e : CTPhoton) (s : Bool) (u : Bool) : Role :=
  if s then .free else
    match e with
    | .transverse _ _ => .transverse
    | .coulomb l r => match (if u then r else l) with
      | .low => .temporal
      | _ => .free

theorem role_eq (e : CTPhoton) (s u : Bool) (p : V) :
    (role e s u).price p = soft e s p u := by
  cases s with
  | true => rfl
  | false =>
    cases e with
    | transverse => rfl
    | coulomb l r => cases u <;> cases l <;> cases r <;> rfl

def timeOnly (t : ℝ) : V := EuclideanSpace.single 0 t

theorem time_zero (t : ℝ) : point (timeOnly t)=0 := by
  ext i
  change (orderedPhotonChart (timeOnly t)).2 i=0
  simp [ordered_photon_chart_space,timeOnly,EuclideanSpace.single_apply]

theorem full_coordinate (p : V) (j : Fin 4) : ‖p j‖≤transverseRadius p := by
  cases j using Fin.cases with
  | zero =>
    rw [Real.norm_eq_abs,transverseRadius,ordered_photon_chart_time]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs];exact le_add_of_nonneg_right (sq_nonneg _)
  | succ i =>
    rw [←ordered_photon_chart_space (p:=p) (j:=i)]
    exact (PiLp.norm_apply_le (point p) _).trans (spatial_le p)

theorem time_offset (p : V) (j : Fin 4) : ‖(timeOnly (p 0)-p) j‖≤‖point p‖ := by
  cases j using Fin.cases with
  | zero => simp [timeOnly]
  | succ i =>
    have he := PiLp.norm_apply_le (point p) i
    simpa [timeOnly,EuclideanSpace.single_apply,point,ordered_photon_chart_space] using he

variable {L : Type*} [Fintype L] [DecidableEq L] {f : (L → V) → ℂ}

omit [Fintype L] in
theorem extend_temporal (hc : Continuous f) (i : L)
    (h : ∀ q : L → V,point (q i)=0 → q i 0≠0 → f q=0)
    {q : L → V} (hq : point (q i)=0) : f q=0 := by
  by_cases ht : q i 0=0
  · let x := fun t : ℝ => q + Pi.single i (timeOnly t)
    have hx : Continuous x := by
      have he : x = fun t : ℝ => q+t • (Pi.single i (timeOnly 1) : L → V) := by
        funext t
        ext j k
        by_cases hj : j=i
        · simp [x,hj,timeOnly,EuclideanSpace.single_apply]
        · simp [x,hj]
      rw [he]
      fun_prop
    have h₀ : x 0=q := by
      have he : timeOnly 0=0 := by ext j;simp [timeOnly,EuclideanSpace.single_apply]
      simp [x,he]
    have h₁ : Tendsto (fun t => f (x t)) (𝓝[>] (0:ℝ)) (𝓝 (f q)) := by
      have hg := ((hc.comp hx).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
      rw [Function.comp_apply,h₀] at hg
      exact hg
    have h₂ : (fun t => f (x t)) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht'
      apply h
      · rw [show x t i=q i+timeOnly t by simp [x]]
        change spaceProjection _=0
        rw [map_add,show spaceProjection (q i)=0 from hq,
          show spaceProjection (timeOnly t)=0 from time_zero t,add_zero]
      · simpa [x,ht,timeOnly] using (show 0<t from ht').ne'
    exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' h₂.symm)
  exact h q hq ht

omit [Fintype L] [DecidableEq L] in
theorem role_zero (i : L) (l : Role)
    (hv : l=.transverse → ∀ q : L → V,q i=0 → f q=0)
    (ht : l=.temporal → ∀ q : L → V,point (q i)=0 → f q=0) :
    Cancels i l.price (fun p : Unit × (L → V) => f p.2) := by
  intro p hp
  cases l with
  | free => exact (lt_irrefl 1 hp).elim
  | transverse =>
    have he : transverseRadius p < 1 := (min_lt_iff.mp hp).resolve_left (lt_irrefl _)
    refine ⟨-p,fun j => ?_,fun _ q hq => hv rfl q (by simpa using hq)⟩
    simpa only [Role.price,min_eq_right he.le,PiLp.neg_apply,norm_neg] using full_coordinate p j
  | temporal =>
    have he : ‖point p‖ < 1 := (min_lt_iff.mp hp).resolve_left (lt_irrefl _)
    refine ⟨timeOnly (p 0)-p,fun j => ?_,fun _ q hq => ht rfl q ?_⟩
    · simpa only [Role.price,min_eq_right he.le] using time_offset p j
    · rw [hq,show p+(timeOnly (p 0)-p)=timeOnly (p 0) by abel]
      exact time_zero _

end UV.BoxLimit