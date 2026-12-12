import UV.TemporalResidues

noncomputable section
open Complex Filter Matrix Set
open scoped Topology Matrix
namespace UV.TemporalResidues
open private temporalScaledInv temporalScaledInv_continuousAt temporalScaledInv_eq
  temporalScaledInv_zero from UV.ContinuationChargeResidue

variable {d : ℕ} {S : Type*}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

theorem simple (ε : ChargePlane S → Fin d → ℝ)
    (C Q : ChargePlane S → Mat) (plane : ChargePlane S)
    (z : ℂ) (hz : ∀ a ∈ levels (ε plane), z+(a:ℂ)≠0)
    (diag : ∀ a ∈ levels (ε plane), weight (ε plane) (Q plane) a a=0) :
    let e := ε plane
    let L := levels e
    let c := fun a => (temporalEnergyProjection e a * C plane).trace
    temporalContactCoefficient ε C Q plane z =
      ∑ a ∈ L, (z+(a:ℂ))⁻¹ * residual L c (weight e (Q plane)) a := by
  intro e L c
  let r := fun a : ℝ => (z+(a:ℂ))⁻¹
  let w := weight e (Q plane)
  have expand : temporalContactCoefficient ε C Q plane z =
      (∑ a ∈ L,r a * c a) - ∑ a ∈ L, ∑ b ∈ L,r a*r b*w b a := by
    simp only [temporalContactCoefficient,resolution,Finset.sum_mul,Finset.mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,block,smul_eq_mul]
    simp [c,L,r,w,e,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
  rw [expand,fractions _ _ diag z hz]
  simp only [residual,mul_sub,Finset.sum_sub_distrib,r,e,L]

theorem regular_near (L : Finset ℝ) (a : ℝ) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ b ∈ L,(t - (a:ℂ)) + b ≠ 0 := by
  rw [Filter.eventually_all_finset]
  intro b _
  by_cases eq : b=a
  · subst b
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (show t ≠ 0 from ht)
  · have h : ContinuousAt (fun t : ℂ => t - (a:ℂ) + b) 0 := by fun_prop
    apply (h.eventually_ne (by rw [zero_sub,neg_add_eq_sub]; exact sub_ne_zero.mpr (by exact_mod_cast eq))).filter_mono nhdsWithin_le_nhds

theorem zero_iff (ε : ChargePlane S → Fin d → ℝ)
    (C Q : ChargePlane S → Mat) (plane : ChargePlane S) :
    let e := ε plane
    let L := levels e
    let c := fun a => (temporalEnergyProjection e a * C plane).trace
    let w := weight e (Q plane)
    (∀ z : ℂ, (∀ a ∈ L,z+(a:ℂ)≠0) → temporalContactCoefficient ε C Q plane z=0) ↔
      (∀ a ∈ L, w a a=0) ∧
      (∀ a ∈ L, c a=∑ b ∈ L.erase a, (w a b+w b a)/((b:ℂ)-a)) := by
  intro e L c w
  constructor
  · intro h
    have hd (a : ℝ) (_ : a ∈ L) : w a a = 0 := by
      have H := temporal_contact_double_pole ε C Q plane a
      have lim : Tendsto (fun t : ℂ => t^2 * temporalContactCoefficient ε C Q plane (t - (a:ℂ)))
          (𝓝[≠] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [regular_near L a] with t ht
        rw [h _ ht,mul_zero]
      exact neg_eq_zero.mp (tendsto_nhds_unique H lim)
    refine ⟨hd,fun a ha => sub_eq_zero.mp ?_⟩
    let B := residual L c w
    let F := fun t => ∑ b ∈ L, temporalScaledInv a b t * B b
    have H : ContinuousAt F 0 := by
      exact tendsto_finset_sum L (fun b _ => (temporalScaledInv_continuousAt a b).tendsto.mul
        (tendsto_const_nhds (x:=B b)))
    have nz : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [regular_near L a,self_mem_nhdsWithin] with t ht hn
      have hn' : t ≠ 0 := hn
      have eq := h _ ht
      rw [simple ε C Q plane _ ht hd] at eq
      change (∑ b ∈ L, ((t-(a:ℂ))+b)⁻¹ * B b) = 0 at eq
      unfold F
      simp_rw [temporalScaledInv_eq _ _ t hn',mul_assoc,←Finset.mul_sum,eq,mul_zero]
    have eq := tendsto_nhds_unique (H.continuousWithinAt (s:={0}ᶜ)) nz
    change B a = 0
    simpa [F,temporalScaledInv_zero,ha] using eq
  · rintro ⟨diag,cancel⟩ z hz
    rw [simple ε C Q plane z hz diag]
    exact Finset.sum_eq_zero fun a ha => by
      change _ * residual L c w a = 0
      rw [residual,cancel _ ha,sub_self,mul_zero]

end UV.TemporalResidues
