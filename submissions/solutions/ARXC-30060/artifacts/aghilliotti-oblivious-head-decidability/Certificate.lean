import Mathlib.Tactic

namespace ObliviousHeads

def pairsAsWord : List (Symbol × Symbol) → List Symbol
  | [] => []
  | (left, right) :: rest => left :: right :: pairsAsWord rest

variable {State Symbol : Type} [DecidableEq Symbol]

/-- Check the guessed outputs by popping and appending to a queue. -/
def queueCheck (delta : State → Symbol → State × (Symbol × Symbol)) :
    State → List Symbol → List (Symbol × Symbol) → Option State
  | state, _, [] => some state
  | _, [], _ :: _ => none
  | state, input :: queue, pair :: rest =>
    let (next, output) := delta state input
    if pair = output then queueCheck delta next (queue ++ [pair.1, pair.2]) rest
    else none

/-- Check the same guessed pairs using a head that only advances along the tape. -/
def scanCheck (delta : State → Symbol → State × (Symbol × Symbol)) :
    State → List Symbol → List (Symbol × Symbol) → Option State
  | state, _, [] => some state
  | _, [], _ :: _ => none
  | state, input :: tape, pair :: rest =>
    let (next, output) := delta state input
    if pair = output then scanCheck delta next tape rest
    else none

/-- The certificate parser and the literal FIFO operation agree for all steps. -/
theorem scan_eq_queue (delta : State → Symbol → State × (Symbol × Symbol))
    (state : State) (queue : List Symbol) (pairs : List (Symbol × Symbol))
    (nonempty : queue ≠ []) :
    scanCheck delta state (queue ++ pairsAsWord pairs) pairs =
      queueCheck delta state queue pairs := by
  induction pairs generalizing queue state with
  | nil => cases queue <;> simp [scanCheck, queueCheck]
  | cons pair pairs ih =>
    cases queue with
    | nil => exact (nonempty rfl).elim
    | cons input queue =>
      rcases pair with ⟨left, right⟩
      rcases ht : delta state input with ⟨next, output⟩
      simp only [pairsAsWord, List.cons_append, scanCheck, queueCheck, ht]
      congr 1
      have hne : queue ++ [left, right] ≠ [] := by simp
      simpa [List.append_assoc] using ih next (queue ++ [left, right]) hne

/-- The stream always contains a fresh unconsumed symbol after a fixed seed. -/
theorem head_has_input (seed consumed : Nat) (hseed : 0 < seed) :
    consumed < seed + 2*consumed := by
  omega

/-- The two append positions, in one-based coordinates, are consecutive. -/
theorem pair_positions (seed consumed : Nat) :
    seed + 2*consumed + 1 + 1 = seed + 2*(consumed+1) := by
  omega

end ObliviousHeads

#print axioms ObliviousHeads.scan_eq_queue
#print axioms ObliviousHeads.head_has_input
#print axioms ObliviousHeads.pair_positions
