import UV.PauliFierzCompare

/-! Components of the free energy graph control the three components of total photon momentum and square root of photon energy, and conversely. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

theorem columns {f:ℕ→Values}:CauchySeq f↔∀ i:Row,CauchySeq (fun n=>f n i):=by
  constructor
  · intro c i
    obtain ⟨w,a⟩:=cauchySeq_tendsto_of_complete c
    exact (((PiLp.continuous_apply 2 (fun _:Row=>Fock) i).tendsto w).comp a).cauchySeq
  intro h
  choose w a using fun i=>cauchySeq_tendsto_of_complete (h i)
  have s:Tendsto (fun n=>fun i=>f n i) atTop (𝓝 w):=tendsto_pi_nhds.mpr a
  exact (((PiLp.continuous_toLp 2 (fun _:Row=>Fock)).tendsto w).comp s).cauchySeq

theorem cauchy_scale {u:ℕ→Fock} (h:CauchySeq u) (a:ℝ):CauchySeq (fun n=>a • u n):=by
  obtain ⟨_,l⟩:=cauchySeq_tendsto_of_complete h
  exact (l.const_smul a).cauchySeq

theorem cauchy_minus {u v:ℕ→Fock} (h:CauchySeq u) (j:CauchySeq v):
    CauchySeq (fun n=>u n-v n):=by
  obtain ⟨_,l⟩:=cauchySeq_tendsto_of_complete h
  obtain ⟨_,k⟩:=cauchySeq_tendsto_of_complete j
  exact (l.sub k).cauchySeq

theorem embed_scale (a:ℝ) (z:D) :embed (a • z)=a • embed z:=by
  rw [←Complex.coe_smul a,map_smul,Complex.coe_smul]

theorem free_columns {u:ℕ→D} (h:CauchySeq (fun n=>embed (u n))):
    CauchySeq (fun n=>B.feature x 0 (u n)) ↔
      CauchySeq (fun n=>embed (root_symbol.action.op (u n))) ∧
      ∀ i,CauchySeq (fun n=>embed ((k_symbol i).action.op (u n))):=by
  rw [columns]
  change (∀ j,CauchySeq (fun n=>embed (B.piece x 0 j (u n))))↔_
  constructor
  · intro c
    refine ⟨c (some none),fun i=>?_⟩
    have a:=cauchy_scale (c (some (some i))) (√B.scale)⁻¹
    simp only [piece,velocity,zero_smul,sub_zero,LinearMap.smul_apply,embed_scale,
      inv_smul_smul₀ (sqrt_pos_of_pos B.scale_pos).ne',drift,LinearMap.sub_apply,
      LinearMap.id_apply,map_sub] at a
    simpa only [sub_sub_cancel] using cauchy_minus (cauchy_scale h (B.P i)) a
  rintro ⟨r,c⟩ (_|(_|i))
  · simp only [piece,LinearMap.smul_apply,LinearMap.id_apply,embed_scale]
    exact cauchy_scale h _
  · exact r
  simp only [piece,velocity,zero_smul,sub_zero,LinearMap.smul_apply,embed_scale,
    drift,LinearMap.sub_apply,LinearMap.id_apply,map_sub]
  exact cauchy_scale (cauchy_minus (cauchy_scale h _) (c i)) _


end Charge

end UV.PauliFierz
