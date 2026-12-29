import UV.ContinueThinCurrentSmearing
import UV.ZeroPhotonTransfer

/-! Photon configurations in ordered coordinates. The photon number is unrestricted. The symmetric sector will carry the factorial weight on each finite length. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane

abbrev Mode := Spatial × Fin 2
abbrev Config := List Mode

def code (x:Config) : ℕ × (ℕ→Mode) := (x.length,fun i=>x.getD i 0)

scoped instance configSpace : MeasurableSpace Config := MeasurableSpace.comap code inferInstance

theorem code_m : Measurable code := Measurable.of_comap_le le_rfl

theorem length_m : Measurable (List.length (α:=Mode)) := code_m.fst
theorem slot_m (i:ℕ) : Measurable (fun x:Config=>x.getD i 0) :=
  (measurable_pi_apply i).comp code_m.snd

variable {Ω:Type} [MeasurableSpace Ω]

theorem config_m {x:Ω→Config} (l:Measurable (fun u=>(x u).length))
    (s:∀ i, Measurable (fun u=>(x u).getD i 0)) : Measurable x := by
  have h:Measurable (code ∘ x):=l.prodMk (measurable_pi_lambda _ s)
  exact fun _ ⟨_,a,e⟩=>e ▸ h a

theorem cons_m {k:Ω→Mode} {x:Ω→Config} (a:Measurable k) (b:Measurable x) :
    Measurable (fun u=>k u::x u) := by
  refine config_m ((length_m.comp b).add_const 1) ?_
  rintro (_|i)
  · exact a
  exact (slot_m i).comp b

theorem tuple_m (n:ℕ) : Measurable (List.ofFn (α:=Mode) (n:=n)) := by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    simp only [show (List.ofFn (α:=Mode) (n:=n+1))=
      (fun f=>f 0::List.ofFn (fun i:Fin n=>f i.succ)) from funext fun _=>List.ofFn_succ]
    exact cons_m (measurable_pi_apply 0)
      (ih.comp (measurable_pi_lambda _ fun i=>measurable_pi_apply i.succ))

def decode (p:ℕ × (ℕ→Mode)) := List.ofFn (fun i:Fin p.1=>p.2 i)

theorem decode_m : Measurable decode := by
  apply measurable_from_prod_countable_right
  intro n
  exact (tuple_m n).comp (measurable_pi_lambda _ fun i=>measurable_pi_apply i.val)

theorem rebuild (x:Config) : decode (code x)=x := by
  have h:(fun i:Fin x.length=>x.getD i 0)=x.get:=by
    funext i
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]
    rfl
  exact (congrArg List.ofFn h).trans (List.ofFn_get x)

theorem on_config {Y:Type} [MeasurableSpace Y] {F:Ω × Config→Y}
    (m:∀ n:ℕ, Measurable (fun z:Ω × (Fin n→Mode)=>F (z.1,List.ofFn z.2))) :
    Measurable F := by
  let G (u:ℕ × Ω × (ℕ→Mode)):=F (u.2.1,decode (u.1,u.2.2))
  have a:Measurable G:=by
    apply measurable_from_prod_countable_right
    intro n
    exact (m n).comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i=>
      (measurable_pi_apply i.val).comp measurable_snd))
  have b:Measurable (fun u:Ω × Config=>G (u.2.length,u.1,(code u.2).2)):=
    a.comp ((length_m.comp measurable_snd).prodMk (measurable_fst.prodMk (code_m.snd.comp measurable_snd)))
  have eq:(fun u:Ω × Config=>G (u.2.length,u.1,(code u.2).2))=F:=
    funext fun x=>congrArg (fun l=>F (x.1,l)) (rebuild x.2)
  rwa [eq] at b

end UV.PauliFierz
