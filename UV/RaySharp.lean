import UV.RayCollinear
import UV.RayInduction
import UV.RayFinite

/-! Sharp signed four-vector margin when the finite test is positive. Nonpositive minima have explicit collinear witnesses. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


theorem exact_test [Nonempty (Fin L)] (C : Matrix ι (Fin L) ℝ)
    (hc : faithful (rows C)) (h : ι → ℝ) :
    ∃ v∈directions (rows C),
      let a := g (rows C) h v
      (∀ x∈directions (rows C),a≤g (rows C) h x) ∧
      (∀ t : V,‖t‖=1 → ‖along v t‖=1 ∧ score C h (along v t)=a) ∧
      ((∀ k : K,‖k‖=1 → 0<score C h k) ↔ 0<a) ∧
      (0≤a → IsLeast (score C h '' Metric.sphere (0:K) 1) a ∧
        ∀ k, c4*score C h k=(∫ t,g (rows C) h (project k t) ∂uniform) ∧
          a*(∫ t,‖project k t‖ ∂uniform) ≤ c4*score C h k ∧ a*‖k‖≤score C h k) := by
  obtain ⟨v,hv,hmin⟩ := directions_min h (directions_nonempty hc)
  refine ⟨v,hv,?_⟩
  intro a
  have H {t : V} (ht : ‖t‖=1) : ‖along v t‖=1 ∧ score C h (along v t)=a :=
    ⟨(along_norm v ht).trans hv.1,along_score C h v ht⟩
  have hl {k : K} (hk : ‖k‖=1) (ha : 0≤a) : a≤score C h k := by
    simpa only [hk,mul_one] using (lift C h k ha (test hc h ha hmin)).2.2
  obtain ⟨hn,he⟩ := H (e_unit 0)
  refine ⟨hmin,fun _ ht => H ht,⟨fun hp => (hp _ hn).trans_eq he,
    fun ha k hk => ha.trans_le (hl hk ha.le)⟩,fun ha => ⟨?_,fun k => lift C h k ha (test hc h ha hmin)⟩⟩
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr hn,he⟩,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  exact hl (mem_sphere_zero_iff_norm.mp hk) ha

end UV.RayMargin
