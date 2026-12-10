/-
Agree.Kernel — stage 01: kernels, factorisation, co-determination.

Informal sources: notes/01 (01.DEF2, 01.THM1, 01.THM2, 01.THM6, 01.CEX2).
Assumptions: none beyond Lean's core logic and Mathlib; `Classical` is used for choice in
`factorisation` (as in the informal proof, which picks a preimage).
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

namespace Agree

variable {Ω S T : Type*}

/-- 01.DEF2 (kernel inclusion). `KerLe s t` says: whenever `s` does not distinguish two scenarios,
neither does `t`. Equivalently `ker s ⊆ ker t`. -/
def KerLe (s : Ω → S) (t : Ω → T) : Prop :=
  ∀ a b, s a = s b → t a = t b

/-- 01.THM1 (factorisation lemma). `t` can be computed from `s` iff `ker s ⊆ ker t`.
The hypothesis `[Nonempty T]` is needed for the `⇐` direction (to define `f` off the image of `s`);
the informal proof used it in the same way. -/
theorem factorisation [Nonempty T] (s : Ω → S) (t : Ω → T) :
    (∃ f : S → T, t = f ∘ s) ↔ KerLe s t := by
  classical
  constructor
  · rintro ⟨f, rfl⟩ a b h
    simp [Function.comp, h]
  · intro h
    refine ⟨fun y => if hy : ∃ a, s a = y then t hy.choose else Classical.arbitrary T, ?_⟩
    funext a
    have hy : ∃ a', s a' = s a := ⟨a, rfl⟩
    show t a = (if hy : ∃ a', s a' = s a then t hy.choose else Classical.arbitrary T)
    split
    · next hy' => exact (h _ _ hy'.choose_spec).symm
    · next hn => exact absurd hy hn

variable {ι : Type*} {S' : ι → Type*}

/-- The joint response `J ω = (sᵢ ω)ᵢ` (01.THM2). -/
def joint (s : ∀ i, Ω → S' i) : Ω → ∀ i, S' i := fun ω i => s i ω

/-- 01.DEF6 (co-determination): every kernel is contained in every other, i.e. all kernels equal. -/
def CoDetermined (s : ∀ i, Ω → S' i) : Prop :=
  ∀ i j, KerLe (s i) (s j)

theorem kerLe_joint_iff (s : ∀ i, Ω → S' i) (i : ι) :
    KerLe (s i) (joint s) ↔ ∀ j, KerLe (s i) (s j) := by
  constructor
  · intro h j a b hab
    exact congrFun (h a b hab) j
  · intro h a b hab
    funext j
    exact h j a b hab

/-- 01.THM2 (each carries the whole ⇔ co-determination). Stated with `KerLe`; by `factorisation`
this is the same as "the joint response can be computed from every single response" whenever
the joint output type is nonempty. -/
theorem each_carries_whole_iff (s : ∀ i, Ω → S' i) :
    (∀ i, KerLe (s i) (joint s)) ↔ CoDetermined s := by
  simp only [kerLe_joint_iff, CoDetermined]

/-- 01.THM6 (meaning-blindness): an injective relabelling of outputs leaves the kernel unchanged. -/
theorem kerLe_comp_injective {U : Type*} (g : S → U) (hg : Function.Injective g) (s : Ω → S) :
    KerLe (g ∘ s) s ∧ KerLe s (g ∘ s) := by
  constructor
  · intro a b h
    exact hg h
  · intro a b h
    simp [Function.comp, h]

/-- 01.CEX2 (co-determined but opposed), in its smallest form. Scenario = `Bool`; entity 1 "says"
`ω`, entity 2 "does" `!ω`. Kernels are equal (both injective), yet with the shared reading
"output = what happens" they never match. -/
theorem codetermined_but_opposed :
    let s : Fin 2 → Bool → Bool := fun i => if i = 0 then id else not
    CoDetermined (S' := fun _ => Bool) s ∧ ∀ ω, s 0 ω ≠ s 1 ω := by
  intro s
  refine ⟨?_, ?_⟩
  · intro i j a b h
    fin_cases i <;> fin_cases j <;> simp_all [s]
  · intro ω
    cases ω <;> simp [s]

end Agree
