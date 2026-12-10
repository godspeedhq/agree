/-
Agree.Source — stage 53: execution, origin and authorisation (08.DEF2), built at one moment (08.CEX1).

Two agents `i`, `j`, each choosing a cell (a bit) from those available; the outcome φ holds or not
on each pair of cells (independence of agents: every pair is available). The actual cells are
`ai`, `aj`. Authorisation is will plus deference (08.DEF2), not causal; it is a separate datum.
* Execution by `i`: `i`'s actual cell guarantees φ, and φ is not settled regardless of choices.
* Origin `i`: with `j`'s actual cell fixed, `i`'s actual cell gives φ and some alternative does not.
-/
import Mathlib.Tactic

namespace Agree
namespace Source

structure Moment where
  avI : Bool → Bool
  avJ : Bool → Bool
  o : Bool → Bool → Bool
  ai : Bool
  aj : Bool
  auth : Bool

variable (M : Moment)

def Settled : Prop := ∀ c d, M.avI c = true → M.avJ d = true → M.o c d = true
def ExecI : Prop := (∀ d, M.avJ d = true → M.o M.ai d = true) ∧ ¬ Settled M
def ExecJ : Prop := (∀ c, M.avI c = true → M.o c M.aj = true) ∧ ¬ Settled M
def OriginI : Prop := M.o M.ai M.aj = true ∧ ∃ c, M.avI c = true ∧ M.o c M.aj = false
def AuthI : Prop := M.auth = true

instance : Decidable (Settled M) := by unfold Settled; infer_instance
instance : Decidable (ExecI M) := by unfold ExecI; infer_instance
instance : Decidable (ExecJ M) := by unfold ExecJ; infer_instance
instance : Decidable (OriginI M) := by unfold OriginI; infer_instance
instance : Decidable (AuthI M) := by unfold AuthI; infer_instance

/-- 53.THM1 (two agents): execution without origin is overdetermination. If `i` executes φ but is
not its origin, then `j` executes φ too. For three or more agents see `three_agents`. -/
theorem exec_not_origin (haj : M.avJ M.aj = true) (he : ExecI M) (hno : ¬ OriginI M) : ExecJ M := by
  refine ⟨fun c hc => ?_, he.2⟩
  by_contra hf
  exact hno ⟨he.1 M.aj haj, c, hc, by simpa using hf⟩

/-- 53.COR1 (39.REV9's instrument point): a sole chooser (`j` has one available cell) who executes φ
is an origin of φ. -/
theorem sole_executor_is_origin (haj : M.avJ M.aj = true)
    (hsole : ∀ d, M.avJ d = true → d = M.aj) (he : ExecI M) : OriginI M := by
  by_contra hno
  apply he.2
  intro c d hc hd
  rw [hsole d hd]
  exact (exec_not_origin M haj he hno).1 c hc

/-- A model with switches: `e` execution, `r` origin, `a` authorisation, with `e ∧ ¬r` realised by
overdetermination (φ = "someone chooses yes", both choose yes). -/
def model (e r a : Bool) : Moment where
  avI _ := true
  avJ _ := true
  o c d := if e && r then c else if e then c || d else if r then c && d else d
  ai := true
  aj := true
  auth := a

/-- 53.THM2 (08.CEX1 rebuilt): all eight combinations of execution, origin and authorisation occur;
the row "execution without origin" holds only with overdetermination (another agent also executes,
53.THM1). -/
theorem all_combinations :
    ∀ e r a : Bool,
      (ExecI (model e r a) ↔ e = true) ∧ (OriginI (model e r a) ↔ r = true) ∧
      (AuthI (model e r a) ↔ a = true) := by
  decide

/-- 56.CEX1 (three agents): φ = "i, or both j and k", everyone choosing yes. `i` executes φ (its yes
guarantees φ, which is not settled) and is not its origin (with the others' actual choices, φ holds
whatever `i` does), yet neither `j` nor `k` alone guarantees φ. With more than two agents,
execution without origin needs the others **together** to guarantee φ, not any single one. -/
theorem three_agents :
    let φ : Bool → Bool → Bool → Bool := fun i j k => i || (j && k)
    (∀ j k, φ true j k = true) ∧ ¬ (∀ i j k, φ i j k = true) ∧
    (∀ i, φ i true true = true) ∧
    ¬ (∀ i k, φ i true k = true) ∧ ¬ (∀ i j, φ i j true = true) := by
  decide

end Source
end Agree
