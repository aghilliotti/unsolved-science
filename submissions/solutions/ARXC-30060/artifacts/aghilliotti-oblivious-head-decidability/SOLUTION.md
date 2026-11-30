# Undecidability with two data-independent heads

Holzer, Kutrib and Malcher ask at the end of §4.2 about equivalence and nonemptiness for data-independent multi-head finite automata. Both are undecidable with two deterministic one-way heads, even when the two heads use a fixed schedule. With one head, both are decidable by effective conversion to ordinary finite automata. The undecidability holds for each fixed number of heads at least two and also for the two-way and nondeterministic variants. [Holzer, Kutrib and Malcher, §4.2, open item (2)](https://arxiv.org/pdf/0906.3051v1) · [Expanded 2011 version](https://doi.org/10.1016/j.tcs.2010.08.024)

The authors' earlier section on ordinary multi-head automata allows the positions to depend on the input content. Our construction preserves data independence even on malformed inputs. The later tight hierarchy theorem of Ďuriš, Královič and Pardubská addresses the separate following question (3) in §4.2 about the number of heads. [Ďuriš, Královič and Pardubská, 2020](https://doi.org/10.1016/j.jcss.2020.06.005) · [Catalog audit #1252](https://github.com/Okidoki9903/unsolved-science/pull/1252)

## A queue with at most two appends per pop

Fix a deterministic single-tape Turing machine on a blank one-sided tape whose halting state is accepting. Halting from its blank tape is undecidable. The usual version with machine and input as parameters reduces to it by having the new machine first write the fixed input on its blank tape. At the left boundary, an attempted left move stays at the leftmost cell.

Use a queue machine with finite control. It pops one symbol and, depending on that symbol and its state, appends zero, one or two symbols to the back. Its queue alphabet includes the tape cells, with a cell optionally tagged by the Turing state of a head on it, and two distinct row-ending symbols E1, E2. Initially the queue is one tagged blank cell in the start state, then E1, E2.

A row of the queue is a finite left-aligned tape prefix, including the unique head. By appending one cell at the right per simulated step, the row contains every cell the simulation could have visited. The next value of an old cell is determined by the triple of that cell and its neighbors. It either preserves its tape symbol or writes the symbol specified by a head initially on it. It receives the next head state if the old head stays there or moves into it from a neighbor. The left boundary sentinel tells the update rule to clamp a left move. A right boundary sentinel means there is a blank cell outside the row. The new final cell is blank with no head unless the old head moves into it from the previous final cell.

The queue machine carries out one Turing step in a pass.

1. Pop and buffer the first cell, with the left boundary sentinel as its predecessor.
2. For each further cell popped, the control now has a triple. Append the updated middle cell and keep the two most recent old cells.
3. On popping E1, use the right boundary sentinel to append the updated last cell, followed by the new blank cell with the appropriate head tag if needed.
4. On popping E2, append E1 and E2, and return to the state for the first cell of a row.

The new cells go after the old unread cells and their two delimiters. Thus at the next pass they form exactly the new row. This works also for a one-cell row. If a popped cell bears the accepting tag, the queue machine enters its accepting state. This happens if and only if the Turing machine halts. Each transition uses only a finite state, has at most two appends and needs no lookahead or emptiness test on the queue. The machine can use an absorbing rejecting state on malformed local data. A standard alternative basis for the unbounded storage here is the computational power of deterministic queue automata. [Beier et al., *Diving into the queue*, §2](https://doi.org/10.1051/ita/2018009)

## A two-head finite automaton with a fixed schedule

Introduce a padding symbol *. Simulate every real queue transition by appending its output padded on the right to length two. A pop of * appends ** and leaves the logical queue state unchanged. After acceptance all pops append ** and preserve acceptance. Ignoring padding in the physical queue gives the original logical queue. A real symbol already present in the physical queue has only finitely many symbols ahead of it, and newly appended symbols go after it. Thus padding can delay a real pop but cannot prevent it. The physical queue starts with three symbols and grows by one on every step, so a pop is always available.

A certificate is the length-three seed followed by one output pair for each physical queue step, in order. If the certificate contains t pairs, its length is 3+2t. After i steps the appended output ends at position 3+2i, using positions numbered from 1. Exactly the first i positions of the stream have been popped. In particular, the input letter at position i is the symbol popped by step i, and the required pair occupies positions 3+2i−1 and 3+2i.

The constructed deterministic finite automaton checks this certificate with two one-way heads.

- It verifies the seed with the fast head and leaves the slow head at position 1. A short or mismatching seed latches a failure bit.
- At the start of step i, the slow head is at i and the fast head sees the first symbol of the purported output pair. The control computes the queue transition from the slow symbol and its stored queue state. It compares both fast symbols with the expected pair, leaving the slow head in place while the fast head advances to the second symbol. It then advances both heads one position.
- Encountering the right endmarker in place of the second symbol latches failure. When the fast head finishes, leave it at the endmarker and advance the slow head to the endmarker. Accept exactly if the seed and all pairs matched, the fast pass ended at a pair boundary, and the stored queue state is accepting.

All state updates and pair comparisons use finite memory. The movement schedule depends only on which phase the automaton is in and whether a head sees an endmarker. Data mismatch, logical halting and all other information from ordinary symbols affect only internal flags and the final decision. In particular, on all words of a fixed length, including rejected words, the head positions at every step coincide. Each move is a unit move right or a stay of the kind allowed in the source definition.

Induction on the checked pairs now proves soundness and completeness of the certificate test. Initially the three symbols agree with the queue seed. Assuming the prefix through step i−1 agrees, the slow head sees the true queue symbol at step i, because the queue consists of the previously generated stream with its first i−1 symbols removed. The pair test then checks the unique next two symbols. Conversely any finite prefix of the true output stream ending at a pair boundary passes these checks and is accepted exactly when the queue state has reached acceptance.

## Decision consequences

The language of the constructed two-head automaton is nonempty if and only if the blank-tape Turing machine halts. In fact when it halts there is exactly one certificate at each pair length from the first accepting one onward, because the fixed seed and deterministic padded transitions force every symbol. Therefore emptiness is undecidable, and equivalence is undecidable by comparing the constructed automaton with an always-rejecting automaton over the same alphabet.

Nonemptiness is recursively enumerable, since membership of any finite word is decidable and one can enumerate words. Inequivalence is recursively enumerable by enumerating distinguishing words. On descriptions promised to satisfy data independence, nonemptiness and inequivalence are r.e.-complete, and emptiness and equivalence are co-r.e.-complete. The reduction also makes finiteness and infiniteness undecidable. Complementing the final decision with the same schedule shows undecidability of universality, and inclusion in the empty language reduces emptiness.

The extra heads for any larger fixed head count can be kept on the left endmarker. One-way deterministic automata are instances of both two-way automata and nondeterministic automata. The same construction therefore gives the claimed boundaries for those variants, including the one-head cases, where the standard effective conversion of two-way finite automata to regular language descriptions applies.

## Reproduction

Run `python3 verify.py`. It compares a reference direct Turing simulation with the queue row simulation, and the padded stream with an independent two-head reader on accepted, malformed and truncated words. It also checks equality of head trajectories among all tested inputs of the same length. The general undecidability proof is the reduction above.

`Certificate.lean` proves for an arbitrary deterministic two-output rule that the one-way certificate scan and explicit FIFO verification agree. It also checks the append positions and the fact that the read head always has a symbol available.
