/-
Stage 72 (67.OPEN3): families of obligations over many parties. Joint satisfiability of a family of
obligations (each a set of joint outcomes) is non-emptiness of their intersection: formally the same
notion as agreement of wills (09.DEF1), under another interpretation. So the local-vs-collective
results for agreement (28, 41, 61) apply to obligations unchanged.
-/
import Agree.Profiles
import Agree.Gluing

namespace Agree.ObligationFamilies

variable {ι X : Type*}

/-- A family of obligations (one per source, each a set of joint outcomes) is jointly satisfiable
if some joint outcome meets them all. -/
def JointlySatisfiable (O : ι → Set (ι → X)) : Prop := (⋂ i, O i).Nonempty

/-- 72.THM1. Joint satisfiability of obligations is agreement (09.DEF1) of the same family read as
wills. -/
theorem jointly_iff_agreement (O : ι → Set (ι → X)) :
    JointlySatisfiable O ↔ (agreementSet O).Nonempty := Iff.rfl

/-- 72.THM2 (self-regarding obligations never conflict collectively). If each party's obligation
constrains only its own act and is individually satisfiable, the family is jointly satisfiable. -/
theorem self_regarding_jointly (A : ι → Set X) (h : ∀ i, (A i).Nonempty) :
    JointlySatisfiable (fun i => {t : ι → X | t i ∈ A i}) :=
  ⟨fun i => (h i).some, Set.mem_iInter.2 fun i => (h i).some_mem⟩

/-- 72.THM3 (relational obligations can conflict only collectively). Three obligations, each
relating two of three parties' binary acts ("0 and 1 act alike", "1 and 2 act differently",
"0 and 2 act alike"): every two are jointly satisfiable, all three are not (28.THM2 read as
obligations). -/
theorem relational_triangle :
    (wAB ∩ wBC).Nonempty ∧ (wBC ∩ wAC).Nonempty ∧ (wAB ∩ wAC).Nonempty ∧
      wAB ∩ wBC ∩ wAC = ∅ := by
  refine ⟨⟨![true, true, false], ?_⟩, ⟨![true, false, true], ?_⟩, ⟨fun _ => true, ?_⟩,
    triangle_no_joint⟩ <;> simp [wAB, wBC, wAC]

end Agree.ObligationFamilies
