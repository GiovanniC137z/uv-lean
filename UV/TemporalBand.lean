import UV.TemporalDomain
import UV.FurtherTemporalAnalytic
import Mathlib.Analysis.NormedSpace.Connected

/-! Nonzero limiting response on either vectorial pole character, on every unit band strictly above the absolute external frequency. -/

noncomputable section
open Complex Filter Matrix Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Elementwise
namespace UV.TemporalResidues
variable {d : ℕ} {S : Type*} {ν : ℝ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ


open private furtherTemporalFrequency_eq temporal_frequency_injective from UV.FurtherTemporalAnalytic

theorem high_domain {u : ℝ} (hu : |ν|<u) (e : Fin d → ℝ) (b : Bool) :
    furtherTemporalFrequency b u∈(poles e ν)ᶜ := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  rw [outside]
  constructor <;> intro i h <;> have T := congrArg Complex.im h <;>
    cases b <;> simp [furtherTemporalFrequency_eq] at T <;> linarith

theorem active (ε : ChargePlane S → Fin d → ℝ)
    (C Q : ChargePlane S → Mat) (plane : ChargePlane S) (hQ : Q plane≠0) (hn : ν≠0)
    (b : Bool) {a : ℝ} (ha : |ν|<a) :
    ∃ u∈Icc a (a+1),shifted (ε plane) (C plane) (Q plane) ν (furtherTemporalFrequency b u)≠0 := by
  by_contra! hz
  let e := ε plane
  let N := shifted e (C plane) (Q plane) ν
  let f := furtherTemporalFrequency b
  let Ω := (poles e ν)ᶜ
  have hcl : f a ∈ closure ({z | N z = 0} \ {f a}) := by
    let v := fun n : ℕ => a+((n:ℝ)+2)⁻¹
    have hv : Tendsto v atTop (𝓝 a) := by
      simpa [v] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_add a
    apply mem_closure_of_tendsto ((furtherTemporalFrequency_continuous b).continuousAt.tendsto.comp hv)
    apply Eventually.of_forall
    intro n
    have hpos : 0 < ((n:ℝ)+2)⁻¹ := by positivity
    have hle : ((n:ℝ)+2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact ⟨hz _ ⟨le_add_of_nonneg_right hpos.le,add_le_add_left hle a⟩,fun he =>
      (by dsimp [v];linarith : v n ≠ a) (temporal_frequency_injective b he)⟩
  have hN : ∀ z∈Ω,N z=0 := (analytic e (C plane) (Q plane) ν).eqOn_zero_of_preconnected_of_mem_closure
    (accessible e ν) (high_domain ha e b) hcl
  obtain ⟨E,_,_,_,hne⟩ := locked_residue ε C Q plane hQ hn
  apply hne
  have h1 (i : Fin d) : ∀ᶠ t : ℂ in 𝓝[≠] 0, t-E-I*ν+e i≠0 := by
    have hc : ContinuousAt (fun t : ℂ => t-E-I*ν+e i) 0 := by fun_prop
    apply mem_nhdsWithin_of_mem_nhds (hc.eventually_ne _)
    rw [show (0:ℂ)-E-I*ν+e i=e i-(E:ℂ)-I*ν by ring]
    exact shifted_ne hn _ _
  have h2 (i : Fin d) : ∀ᶠ t : ℂ in 𝓝[≠] 0, t-E-I*ν+I*ν+e i≠0 := by
    simp only [sub_add_cancel]
    by_cases he : e i = E
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [he] using (show t ≠ 0 from ht)
    · have hc : ContinuousAt (fun t : ℂ => t-E+e i) 0 := by fun_prop
      apply mem_nhdsWithin_of_mem_nhds (hc.eventually_ne _)
      simp only [zero_sub,neg_add_eq_sub,sub_ne_zero]
      exact fun h => he (Complex.ofReal_injective h)
  filter_upwards [eventually_all.mpr h1,eventually_all.mpr h2] with t hx hy
  exact hN _ (outside.mpr ⟨hx,hy⟩)

end UV.TemporalResidues
