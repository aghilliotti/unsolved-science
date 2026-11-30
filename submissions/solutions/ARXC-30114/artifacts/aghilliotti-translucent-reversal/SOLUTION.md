# Reversal for returning nondeterministic automata with translucent letters

The family of languages of returning nondeterministic finite automata with translucent letters is **not closed under reversal**. This answers the open entry in Table 1 of Kutrib, Malcher and Wendlandt. Nagy and Otto asked the question explicitly in 2011, and their 2012 paper states it as Open Problem 6 in the equivalent returning system model. The 2026 paper supplies a separate non-closure proof for the two non-returning variants in Corollary 6. [Kutrib, Malcher and Wendlandt, Table 1 and Corollary 6](https://arxiv.org/html/2606.26683v1) · [Nagy and Otto, p. 10](https://www.scitepress.org/Papers/2011/32725/32725.pdf) · [Nagy and Otto, §6, Open Problem 6](https://doi.org/10.1016/j.jcss.2011.12.009)

## Model

In a state q, the automaton skips the initial letters in its translucency set until it finds the first visible letter. It deletes that letter, chooses an allowed next state and restarts at the beginning of the remaining word. If it finds no visible letter, it sees the endmarker. The usual model can accept or reject at the endmarker. The lower bound below also allows the endmarker to change state and restart without deleting a letter. Each acceptance uses a finite run. This includes the returning nondeterministic model of §2. [Kutrib, Malcher and Wendlandt, §2](https://arxiv.org/html/2606.26683v1#S2)

## A language accepted by a returning automaton

Use the three letters a, c and #, where # is an ordinary input letter distinct from the endmarker. Let S consist of words with exactly one # and equal positive counts of a and c, such that every a and at least one c precede #. The following deterministic returning machine accepts S. Each state skips exactly the letters in its middle column. Every unlisted transition rejects.

| State | Translucent letters | Allowed next operation |
|---|---|---|
| Start | c | Delete a and go to First c |
| First c | a | Delete c and go to Next a |
| Next a | c | Delete a and go to Next c, or delete # and go to Finish |
| Next c | a, # | Delete c and go to Next a |
| Finish | None | Accept on the endmarker |

The initial a and c must both be before #. Each subsequent a must also be before #, and the machine deletes exactly one c for each a, allowing later c deletions on either side of #. On seeing # in Next a the machine deletes it and requires the remaining tape to be empty. Thus every accepted word is in S. Conversely, in any word of S the initial two deletions are available. At each subsequent a deletion a c is still available by equality of the remaining counts. When all a letters are deleted, the machine has also deleted all c letters, so it deletes # and accepts.

## No returning nondeterministic automaton accepts the reverse language

Let T be the reverse of S. Thus T requires every a and at least one c after the unique #, and equal positive counts of the two letters. Suppose a finite returning nondeterministic automaton A accepts exactly T. Take any integer n greater than its number of states and fix an accepting run on

    c^(n−1) # c a^n.

Distinguish the c immediately after # from the n−1 prefix occurrences by its original position throughout the run.

**The run must delete # before the distinguished c, with c visible when it deletes #.** Swap the adjacent # and distinguished c in the initial word. The result c^n # a^n is outside T. Before the first deletion of either member of the pair, the same choices of transition remain possible in both words. A deletion before the pair is unaffected. A deletion beyond the pair requires both letters to be translucent. If the run reaches the endmarker with both still present, both are translucent there, so the same endmarker action is available. If the distinguished c is the first of the two letters deleted, # must be translucent at that step, and the same c is selected after the swap. If # is the first letter deleted and c is translucent then, the same # is selected after the swap. In either case, after this deletion the remaining tape and state coincide, so the original run can be followed to acceptance. If neither is deleted, the final endmarker acceptance itself transfers. Since A rejects the swapped word, the only possibility is that # is deleted first while c is visible. Consequently all n−1 prefix c letters have already been deleted, since any one of them would otherwise be visible before #.

**The run cannot delete an a before #.** If it did, the first such deletion would select the leftmost a. Before this deletion no a, # or distinguished c has been deleted, so all earlier deletions are from the prefix c block. Move that leftmost a to just before # in the original input, giving

    c^(n−1) a # c a^(n−1).

This violates the requirement that every a follow #. All earlier deletions occur before the moved a in both words and therefore still take place. Every earlier endmarker step depends only on which letters are still present, so it also transfers. When the original run deletes its first a, both # and the distinguished c must be translucent. After moving the a, the same transition again deletes it, leaving exactly the original tape and state at that point. This would accept the second word outside T.

It follows that the only letters deleted before # are the n−1 prefix c's. Record the starting state and the state immediately after each of these deletions. These n states contain a repetition at indices i<j, with index zero for the initial state. Shorten the input's initial c block by j−i and copy the original transitions through the first i deletions, choosing the same nondeterministic transitions. A copied deletion still selects the first c of the prefix because the shortened block contains at least i letters initially. Endmarker steps also remain valid. Before the first i deletions have finished, the remaining prefix still contains a c, and the distinguished c remains present throughout. In fact the remaining letters have the same set of symbols in both runs at every copied step.

After the i-th deletion the shortened run and the original run just after its j-th deletion have the same state and the same remaining tape. When i=0, the shortened run is still in the initial configuration. Follow the rest of the original run to acceptance. The shortened input has n a's and n−(j−i) c's, so it is outside T. This contradiction proves that T has no returning nondeterministic recognizer.

The construction uses a fixed alphabet of three letters and a five-state returning deterministic recognizer for S. The proof excludes every finite returning nondeterministic recognizer for T, even if state changes at the endmarker are permitted.

## Reproduction

Run `python3 verify.py`. It exhaustively compares the explicit five-state machine with the language definition on all words of length at most 11. A separate trace checker verifies the local replay steps and the effect of shortening the unary prefix.

`Reversal.lean` formalizes nonrecognizability for returning nondeterministic automata that halt when they see the endmarker. It proves the forced unary prefix from the two illegal rearrangements, shortens a finite-state path while preserving its endpoints, and derives the contradiction against the exact language definition.
