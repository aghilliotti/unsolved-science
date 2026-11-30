# Unsolved Science submission forms

Each form opens one upstream pull request with a filled title and checklist. The submission record credits **@aghilliotti**. The site awards points after upstream review and merge.

## Ready to submit

### ARXM-30121 · Disprove the shifted-sum assertion for pure O-sequences in Section 3(B)

**Points if merged** · 500 (solution)

**Credit requires maintainer review.** [Earlier PR #483](https://github.com/Okidoki9903/unsolved-science/pull/483) addresses Problems 4 and 5 under the same catalog ID. This contribution settles Section 3, Assumption (B). The repository applies its first-verified rule to the whole ID.

Disproves Assumption (B) in Section 3 of Migliore–Nagel–Zanello. The pure O-sequences (1,2,2,2,2,1) and (1,4,7,10,4) have shifted sum (1,3,6,9,12,5), whose nondecreasing initial segment is differentiable. A three-case counting argument proves that no set of five quintic monomials in three variables can realize the required cubic and quartic counts together. Exhaustive divisor-set enumeration independently checks all 20,349 candidate sets. Lean checks the inputs and proves the three-variable obstruction using an independent exact integer weight certificate.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/arxm-30121-shifted-pure-o-counterexample?expand=1&title=%5BARXM-30121%5D+Disprove+the+shifted-sum+assertion+for+pure+O-sequences+in+Section+3%28B%29&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30121%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30121%2Faghilliotti-shifted-pure-o-counterexample.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Python+exact+integer+enumeration%0A%0A%23%23%23+Summary%0ADisproves+Assumption+%28B%29+in+Section+3+of+Migliore%E2%80%93Nagel%E2%80%93Zanello.+The+pure+O-sequences+%281%2C2%2C2%2C2%2C2%2C1%29+and+%281%2C4%2C7%2C10%2C4%29+have+shifted+sum+%281%2C3%2C6%2C9%2C12%2C5%29%2C+whose+nondecreasing+initial+segment+is+differentiable.+A+three-case+counting+argument+proves+that+no+set+of+five+quintic+monomials+in+three+variables+can+realize+the+required+cubic+and+quartic+counts+together.+Exhaustive+divisor-set+enumeration+independently+checks+all+20%2C349+candidate+sets.+Lean+checks+the+inputs+and+proves+the+three-variable+obstruction+using+an+independent+exact+integer+weight+certificate.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThis+answers+Section+3%2C+Assumption+%28B%29%2C+of+Migliore%2C+Nagel+and+Zanello.+The+two+pure+inputs+give+a+shifted+sum+whose+nondecreasing+part+is+differentiable%2C+but+the+sum+is+not+pure.+The+included+proof+explains+why+three+variables+suffice.+Run+python3+verify.py+in+the+artifact+directory+to+check+all+20%2C349+possibilities.+Lean+4.36+verifies+the+finite+rank+and+covering+arguments.+Open+PR+%23483+addresses+Problems+4+and+5+in+the+same+survey.+We+request+separate+review+for+this+distinct+result+on+Assumption+%28B%29.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FARXM-30121%2Fartifacts%2Faghilliotti-shifted-pure-o-counterexample%2FCounterexample.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

### FORM-21566 · Disprove Conjectures 3 and 4 on additive functions at shifted primes

**Points if merged** · 500 (solution)

Refutes Kátai and Phong's 2015 Conjectures 3 and 4 with a complete Lean-checked counterexample. The real completely additive function v_3(n)/2 takes equal values at p+3 and p+9 for every prime p and equals 1/2 at n=3. The same construction works at every odd prime q with shifts q and q².

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/form-21566-shifted-prime-valuations?expand=1&title=%5BFORM-21566%5D+Disprove+Conjectures+3+and+4+on+additive+functions+at+shifted+primes&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21566%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-21566%2Faghilliotti-shifted-prime-valuations.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Mathlib+v4.36.0%0A%0A%23%23%23+Summary%0ARefutes+K%C3%A1tai+and+Phong%27s+2015+Conjectures+3+and+4+with+a+complete+Lean-checked+counterexample.+The+real+completely+additive+function+v_3%28n%29%2F2+takes+equal+values+at+p%2B3+and+p%2B9+for+every+prime+p+and+equals+1%2F2+at+n%3D3.+The+same+construction+works+at+every+odd+prime+q+with+shifts+q+and+q%C2%B2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AFor+every+prime+p%2C+the+function+v%E2%82%83%28n%29%2F2+has+the+same+value+at+p%2B3+and+p%2B9.+Its+value+at+3+is+one+half%2C+so+the+vanishing+conclusions+in+the+2015+paper+both+fail.+The+proof+covers+every+prime+and+extends+the+construction+to+shifts+q+and+q%C2%B2+for+all+odd+primes+q.+Reproduce+with+python+tools%2Flean_check.py+--require-compile+on+the+listed+file.+Lean+4.36.0+compiled+both+disproofs+and+the+repository+checker+audited+19+declarations.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FFORM-21566%2Fartifacts%2Faghilliotti-shifted-prime-valuations%2FShiftedPrimeValuations.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

### FORM-21605 · Disprove the common-phase conjectures for consecutive integers

**Points if merged** · 500 (solution)

Refutes Conjecture 3 of De Koninck, Kátai and Phong (2019) with a complete Lean-checked counterexample. The completely additive function sqrt(2)(v_2+2v_3) has constant consecutive differences on a positive-density progression. Reciprocal summability forces the logarithmic coefficient to vanish and the two exceptional primes cannot share a phase modulo rational corrections. Exponentiating the same example gives a companion counterexample to Conjecture 1.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/form-21605-two-prime-phases?expand=1&title=%5BFORM-21605%5D+Disprove+the+common-phase+conjectures+for+consecutive+integers&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21605%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-21605%2Faghilliotti-two-prime-phases.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Mathlib+v4.36.0%0A%0A%23%23%23+Summary%0ARefutes+Conjecture+3+of+De+Koninck%2C+K%C3%A1tai+and+Phong+%282019%29+with+a+complete+Lean-checked+counterexample.+The+completely+additive+function+sqrt%282%29%28v_2%2B2v_3%29+has+constant+consecutive+differences+on+a+positive-density+progression.+Reciprocal+summability+forces+the+logarithmic+coefficient+to+vanish+and+the+two+exceptional+primes+cannot+share+a+phase+modulo+rational+corrections.+Exponentiating+the+same+example+gives+a+companion+counterexample+to+Conjecture+1.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AIn+the+2019+paper%2C+one+common+phase+is+required+on+all+exceptional+primes.+The+explicit+valuation+function+refutes+Conjecture+3.+A+separate+written+proof+refutes+Conjecture+1%2C+and+Conjecture+2+remains+open+here.+With+the+pinned+Mathlib+cache%2C+run+python+tools%2Flean_check.py+--require-compile+on+the+listed+proof+file.+The+checker+compiled+the+full+Conjecture+3+counterexample+and+audited+38+declarations.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FFORM-21605%2Fartifacts%2Faghilliotti-two-prime-phases%2FConsecutivePhases.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

### ARXM-30194 · Disprove two-tile flip connectivity in Propp’s Problem 19

**Points if merged** · 500 (solution)

Answers James Propp’s Problem 19 in the negative. A simply connected 36-cell hexagonal region has exactly two stones-and-bones tilings, and each is isolated under all two-tile flips. Integer-coordinate witnesses and an exhaustive verifier accompany the proof.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/arxm-30194-trihex-counterexample?expand=1&title=%5BARXM-30194%5D+Disprove+two-tile+flip+connectivity+in+Propp%E2%80%99s+Problem+19&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30194%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30194%2Faghilliotti-trihex-counterexample.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+CaDiCaL+1.9.5%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+James+Propp%E2%80%99s+Problem+19+in+the+negative.+A+simply+connected+36-cell+hexagonal+region+has+exactly+two+stones-and-bones+tilings%2C+and+each+is+isolated+under+all+two-tile+flips.+Integer-coordinate+witnesses+and+an+exhaustive+verifier+accompany+the+proof.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AProblem+19+asks+whether+two-tile+flips+connect+every+pair+of+tilings+of+a+simply+connected+region.+From+the+artifact+directory%2C+run+python3+verify.py+to+enumerate+all+112+tile+placements%2C+both+tilings+and+every+flip.+The+shelling+proof+and+the+isolation+certificate+were+independently+reproduced.+Lean+4.36.0+compiled+Counterexample.lean+and+the+repository+checker+audited+53+declarations.+Earlier+PR+%23550+checked+regions+through+15+cells.+Catalog+audit+%23619+concerns+other+problems+in+the+same+paper.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FARXM-30194%2Fartifacts%2Faghilliotti-trihex-counterexample%2FCounterexample.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

### MATH-10162 · Certify the 499-triangle bound for every single-line replacement

**Points if merged** · 40 (reduction)

An exact sweep proves that replacing any one line of King's 40-line, 499-triangle arrangement cannot increase its triangle count. The check covers all real replacement lines, including concurrent, vertical and parallel cases, and reduces the local search to finite slope and intercept classes.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/math-10162-kobon-40-single-replacement?expand=1&title=%5BMATH-10162%5D+Certify+the+499-triangle+bound+for+every+single-line+replacement&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+reduction%0A-+%2A%2AProblem%3A%2A%2A+MATH-10162%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FMATH-10162%2Faghilliotti-kobon-40-single-replacement.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+C%2B%2B17+with+GMP+exact+rational+arithmetic%2C+Python+exact+geometry%0A%0A%23%23%23+Summary%0AAn+exact+sweep+proves+that+replacing+any+one+line+of+King%27s+40-line%2C+499-triangle+arrangement+cannot+increase+its+triangle+count.+The+check+covers+all+real+replacement+lines%2C+including+concurrent%2C+vertical+and+parallel+cases%2C+and+reduces+the+local+search+to+finite+slope+and+intercept+classes.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5B+%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5B+%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5Bx%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+finite+rational+sweep+covers+all+40+possible+deletions+in+King%E2%80%99s+published+arrangement%2C+including+critical+slopes%2C+parallel+lines+and+vertical+lines.+Each+deletion+has+maximum+499.+The+bundle+includes+the+pinned+numerical+input%2C+offline+reproduction%2C+row-by-row+counts+and+independent+small-case+checks.+This+is+a+local+optimality+result%3B+the+global+40-line+maximum+remains+open.%0A%0ACredited+contributor%3A+%40aghilliotti.%0A)**

## Open

### ARXC-30142 · Certify exact distances for four cases of the binary BCH family

**Points if merged** · 40 (reduction)

[View upstream PR #635](https://github.com/Okidoki9903/unsolved-science/pull/635)

### MATH-10261 · Determine the minimum order of a line-graph counterexample

**Points if merged** · 40 (reduction)

[View upstream PR #638](https://github.com/Okidoki9903/unsolved-science/pull/638)

### ARXM-30043 · Verify separable permutation Möbius extrema through length 14

**Points if merged** · 40 (reduction)

[View upstream PR #640](https://github.com/Okidoki9903/unsolved-science/pull/640)

## Merged

### ARXM-30195 · Two predictors disprove signed-permutation identification

**Points for this merged contribution** · 500 (solution)

[View upstream PR #509](https://github.com/Okidoki9903/unsolved-science/pull/509)

### ARXM-30194 · Verify trihex flip connectivity through 15 cells

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #550](https://github.com/Okidoki9903/unsolved-science/pull/550)

### ARXM-30137 · Reduce the Alon–Tarsi coefficient and construct a zero family

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #584](https://github.com/Okidoki9903/unsolved-science/pull/584)

### CS-0001 · Certify a sharp integral obstruction for the published rank-48 orbit

**Points for this merged contribution** · 20 (dead end)

[View upstream PR #562](https://github.com/Okidoki9903/unsolved-science/pull/562)

### CS-0001 · Reduce a fixed-term rank-48 target to an explicit tensor

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #555](https://github.com/Okidoki9903/unsolved-science/pull/555)

### PHYS-0001 · Bound the distance of commuting binomial-block quantum codes

**Points for this merged contribution** · 20 (dead end)

[View upstream PR #561](https://github.com/Okidoki9903/unsolved-science/pull/561)

### PHYS-0001 · Screen three finite projective-linear quantum code families

**Points for this merged contribution** · 20 (dead end)

[View upstream PR #559](https://github.com/Okidoki9903/unsolved-science/pull/559)

### HLTH-0001 · Bound early alert power when reporting delays shift

**Points for this merged contribution** · 20 (dead end)

[View upstream PR #557](https://github.com/Okidoki9903/unsolved-science/pull/557)

### MATH-10169 · Certify three finite halving-line lower bounds

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #554](https://github.com/Okidoki9903/unsolved-science/pull/554)

### MATH-10169 · Construct simultaneous crossing and halving witnesses

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #583](https://github.com/Okidoki9903/unsolved-science/pull/583)

### MATH-10170 · Construct a 95-tripod packing in a cube of side 20

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #549](https://github.com/Okidoki9903/unsolved-science/pull/549)

### ARXM-30132 · Construct nested bimagic squares over finite fields

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #588](https://github.com/Okidoki9903/unsolved-science/pull/588)

### PHYS-0001 · Reduce finite surface-code distance to voltage constraints

**Points for this merged contribution** · 40 (reduction)

[View upstream PR #585](https://github.com/Okidoki9903/unsolved-science/pull/585)
