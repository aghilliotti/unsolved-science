# Unsolved Science submission forms

Each primary link fills in one upstream pull request’s title and description. Use the short link and copy block if needed. The submission record credits **@aghilliotti**. The site awards points after upstream review and merge.

## Ready to submit

### FORM-20333 · Disprove the graph-energy maximizer in Conjecture 5.13

**Points if merged** · 500 (solution)

Refutes Aouchiche, Caporossi and Hansen’s Conjecture 5.13. At 34 vertices and cycle rank five, the attachment counts (2,1,0,2) beat the proposed (3,0,0,2) by strictly more than 7871/500000 in adjacency energy.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20333-graph-energy-counterexamples?expand=1&title=%5BFORM-20333%5D+Disprove+the+graph-energy+maximizer+in+Conjecture+5.13&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20333%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20333%2Faghilliotti-graph-energy-counterexamples.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+arithmetic%2C+Lean+4.36.0%0A%0A%23%23%23+Summary%0ARefutes+Aouchiche%2C+Caporossi+and+Hansen%E2%80%99s+Conjecture+5.13.+At+34+vertices+and+cycle+rank+five%2C+the+attachment+counts+%282%2C1%2C0%2C2%29+beat+the+proposed+%283%2C0%2C0%2C2%29+by+strictly+more+than+7871%2F500000+in+adjacency+energy.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+check.py%60+in+the+artifact+directory+for+exact+characteristic+polynomials+and+root+bounds.+Lean+checks+bracket+arithmetic.+PROOF.md+proves+the+finite+comparison+and+the+infinite+extensions.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20333-graph-energy-counterexamples-form.md)

### ARXM-30062 · Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4

**Points if merged** · 500 (solution)

Answers García’s Question 4 in the negative. An explicit norm on real ℓ¹ gives a normalized Schauder basis with Property (A), hence 1-almost-greedy. Its one-term Chebyshev greedy error is at least 16/15, while an alternative has error 101/100.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30062-almost-not-semigreedy?expand=1&title=%5BARXM-30062%5D+Disprove+equivalence+of+1-almost-greedy+and+1-semi-greedy+bases+in+Question+4&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30062%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30062%2Faghilliotti-almost-not-semigreedy.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3+exact+rational+arithmetic%0A%0A%23%23%23+Summary%0AAnswers+Garc%C3%ADa%E2%80%99s+Question+4+in+the+negative.+An+explicit+norm+on+real+%E2%84%93%C2%B9+gives+a+normalized+Schauder+basis+with+Property+%28A%29%2C+hence+1-almost-greedy.+Its+one-term+Chebyshev+greedy+error+is+at+least+16%2F15%2C+while+an+alternative+has+error+101%2F100.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+in+the+artifact+directory+for+the+exact+rational+witness.+PROOF.md+proves+the+norm%2C+basis+and+Property+%28A%29+assertions+for+all+vectors.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30062-almost-not-semigreedy-form.md)

### FORM-21036 · Classify metric dimension under positive edge weights and perturbations

**Points if merged** · 500 (solution)

Answers Geneson’s §3.2(2), (3) and (5) for finite connected simple graphs. Exactly the paths have invariant metric dimension under all positive edge weights. The proof describes rational weight strata and gives an exact procedure for the critical perturbation radius and its attainment.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21036-weighted-metric-stability?expand=1&title=%5BFORM-21036%5D+Classify+metric+dimension+under+positive+edge+weights+and+perturbations&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21036%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-21036%2Faghilliotti-weighted-metric-stability.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+arithmetic%2C+Lean+4.36.0+%2F+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Geneson%E2%80%99s+%C2%A73.2%282%29%2C+%283%29+and+%285%29+for+finite+connected+simple+graphs.+Exactly+the+paths+have+invariant+metric+dimension+under+all+positive+edge+weights.+The+proof+describes+rational+weight+strata+and+gives+an+exact+procedure+for+the+critical+perturbation+radius+and+its+attainment.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+check.py%60+in+the+artifact+directory.+Lean+checks+the+singleton+criterion+in+the+unweighted+case.+PROOF.md+proves+the+general+weighted+and+robustness+statements.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21036-weighted-metric-stability-form.md)

### ARXM-30020 · Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)

**Points if merged** · 500 (solution)

[PR #606](https://github.com/Okidoki9903/unsolved-science/pull/606) addresses Problem 3c under the same catalog ID. Separate credit for Problem 3a(i) is subject to the repository’s whole-ID rule.

Solves Problem 3a(i). The Holtz Toeplitz–Hessenberg family is positive stable through order 27 for all 0<t<1. The order-28 matrix A_{28,13,1/5} is unstable, making 27 sharp. Classes (ii)–(iv) remain open here.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30020-holtz-stability-threshold?expand=1&title=%5BARXM-30020%5D+Prove+the+sharp+order-27+stability+threshold+in+Holtz%E2%80%93Schneider+Problem+3a%28i%29&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30020%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30020%2Faghilliotti-holtz-stability-threshold.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+integer+and+rational+arithmetic%0A%0A%23%23%23+Summary%0ASolves+Problem+3a%28i%29.+The+Holtz+Toeplitz%E2%80%93Hessenberg+family+is+positive+stable+through+order+27+for+all+0%3Ct%3C1.+The+order-28+matrix+A_%7B28%2C13%2C1%2F5%7D+is+unstable%2C+making+27+sharp.+Classes+%28ii%29%E2%80%93%28iv%29+remain+open+here.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py+%3E+reproduced.csv%60+in+the+artifact+directory+and+compare+with+stability.csv.+It+checks+5%2C850+symbolic+Hurwitz+minors+and+the+witness%E2%80%99s+negative+order-25+minor.+Open+PR+%23606+addresses+Problem+3c+under+the+same+ID.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30020-holtz-stability-threshold-form.md)

### FORM-20154 · Count marked standard Young tableaux in Han’s Problem 6.2

**Points if merged** · 500 (solution)

Answers the enumeration question in Problem 6.2. A Pfaffian coefficient formula of order at most n+1 counts marked standard Young tableaux in polynomial time and covers the distinguished-cell hook distribution. The separate product-series question remains open.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20154-marked-tableaux-pfaffian?expand=1&title=%5BFORM-20154%5D+Count+marked+standard+Young+tableaux+in+Han%E2%80%99s+Problem+6.2&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20154%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20154%2Faghilliotti-marked-tableaux-pfaffian.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+integer+and+rational+arithmetic%0A%0A%23%23%23+Summary%0AAnswers+the+enumeration+question+in+Problem+6.2.+A+Pfaffian+coefficient+formula+of+order+at+most+n%2B1+counts+marked+standard+Young+tableaux+in+polynomial+time+and+covers+the+distinguished-cell+hook+distribution.+The+separate+product-series+question+remains+open.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py+--max-n+12%60+in+the+artifact+directory+to+compare+exact+counts+with+independent+corner+recursion.+SOLUTION.md+proves+the+identity+for+every+n.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20154-marked-tableaux-pfaffian-form.md)

## Fork verification pending

### FORM-20408 · Exclude a proposed vertex of the four-dimensional torus coloring region

**Points if merged** · 500 (solution)

**Fork verification needs repair.** [Fork verification run](https://github.com/aghilliotti/unsolved-science/actions/runs/46358755645).

Refutes the proposed convex hull in §6 of the Leader collection. The bound 80p_R − 64p_B ≤ 25 − 1/32^4 excludes (5/8, 25/64), including from the asymptotic region. The full region remains open. The argument also excludes independent exact r-covers when 2m+r is prime and r≥2, including (m,r)=(4,3).

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20408-torus-prime-gap?expand=1&title=%5BFORM-20408%5D+Exclude+a+proposed+vertex+of+the+four-dimensional+torus+coloring+region&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20408%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20408%2Faghilliotti-torus-prime-gap.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+modular+arithmetic%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ARefutes+the+proposed+convex+hull+in+%C2%A76+of+the+Leader+collection.+The+bound+80p_R+%E2%88%92+64p_B+%E2%89%A4+25+%E2%88%92+1%2F32%5E4+excludes+%285%2F8%2C+25%2F64%29%2C+including+from+the+asymptotic+region.+The+full+region+remains+open.+The+argument+also+excludes+independent+exact+r-covers+when+2m%2Br+is+prime+and+r%E2%89%A52%2C+including+%28m%2Cr%29%3D%284%2C3%29.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify_spectrum.py%60+in+the+artifact+directory.+Python+and+Lean+check+the+finite+14%2C641-mode+obstruction.+SOLUTION.md+proves+the+recurrence+and+quantitative+gap.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20408-torus-prime-gap-form.md)

### ARXM-30037 · Prove Minkowski indecomposability of every FFS3 realization

**Points if merged** · 500 (solution)

[PR #842](https://github.com/Okidoki9903/unsolved-science/pull/842) addresses Eberhard’s §4 question under the same catalog ID. Separate credit for Yost’s §3 result is subject to the repository’s whole-ID rule.

**Fork verification needs repair.** [Fork verification run](https://github.com/aghilliotti/unsolved-science/actions/runs/46358741201).

Answers Yost’s §3 question in the VADU report. Every convex realization of FFS3 is Minkowski indecomposable. The proof shows that five polar-face relations are independent by a sign contradiction around a five-cycle.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30037-ffs3-indecomposable?expand=1&title=%5BARXM-30037%5D+Prove+Minkowski+indecomposability+of+every+FFS3+realization&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30037%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30037%2Faghilliotti-ffs3-indecomposable.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3+exact+integer+arithmetic%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+Yost%E2%80%99s+%C2%A73+question+in+the+VADU+report.+Every+convex+realization+of+FFS3+is+Minkowski+indecomposable.+The+proof+shows+that+five+polar-face+relations+are+independent+by+a+sign+contradiction+around+a+five-cycle.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60+and+%60lean+Certificate.lean%60.+These+check+the+finite+certificate.+The+general+geometric+argument+is+in+proof.md.+Open+PR+%23842+addresses+Eberhard%E2%80%99s+distinct+%C2%A74+question+under+the+same+ID.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30037-ffs3-indecomposable-form.md)

### FORM-21183 · Classify Coman’s Fermat Conjectures 21–24 under both conventions

**Points if merged** · 500 (solution)

**Fork verification needs repair.** The current-main verification requires an updated showcase feed.

Under the source’s aⁿ≡a convention, Conjectures 21–23 hold and both bases in Conjecture 24 work exactly when k≢1 mod p. The proof also classifies the four claims under the exponent-minus-one convention, including its exceptions.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21183-classify-fermat-conjectures?expand=1&title=%5BFORM-21183%5D+Classify+Coman%E2%80%99s+Fermat+Conjectures+21%E2%80%9324+under+both+conventions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21183%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-21183%2Faghilliotti-fermat-conjectures-21-24.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Mathlib+v4.36.0%0A%0A%23%23%23+Summary%0AUnder+the+source%E2%80%99s+a%E2%81%BF%E2%89%A1a+convention%2C+Conjectures+21%E2%80%9323+hold+and+both+bases+in+Conjecture+24+work+exactly+when+k%E2%89%A21+mod+p.+The+proof+also+classifies+the+four+claims+under+the+exponent-minus-one+convention%2C+including+its+exceptions.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23+Notes+for+the+maintainer%0ACheck+ShiftedFermat.lean+with+%60python+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21183%2Fartifacts%2Faghilliotti-fermat-conjectures-21-24%2FShiftedFermat.lean%60+from+the+repository+root.+Earlier+PR+%23668+concerns+Conjecture+19.+Repository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21183-fermat-conjectures-21-24-form.md)

## Open

### FORM-20694 · Give a 72-point proof for monochromatic unit squares in four dimensions

**Points if merged** · 500 (solution)

[View upstream PR #775](https://github.com/Okidoki9903/unsolved-science/pull/775)

### FORM-21566 · Disprove Conjectures 3 and 4 on additive functions at shifted primes

**Points if merged** · 500 (solution)

[View upstream PR #741](https://github.com/Okidoki9903/unsolved-science/pull/741)

### ARXC-30142 · Certify exact distances for four cases of the binary BCH family

**Points if merged** · 40 (reduction)

[View upstream PR #635](https://github.com/Okidoki9903/unsolved-science/pull/635)

### MATH-10261 · Determine the minimum order of a line-graph counterexample

**Points if merged** · 40 (reduction)

[View upstream PR #638](https://github.com/Okidoki9903/unsolved-science/pull/638)

### ARXM-30043 · Verify separable permutation Möbius extrema through length 14

**Points if merged** · 40 (reduction)

[View upstream PR #640](https://github.com/Okidoki9903/unsolved-science/pull/640)

### MATH-10162 · Certify the 499-triangle bound for every single-line replacement

**Points if merged** · 40 (reduction)

[View upstream PR #772](https://github.com/Okidoki9903/unsolved-science/pull/772)

## Merged

### ARXM-30121 · Disprove the shifted-sum assertion for pure O-sequences in Section 3(B)

**Points for this merged contribution** · 500 (solution)

[View upstream PR #717](https://github.com/Okidoki9903/unsolved-science/pull/717)

### FORM-21605 · Disprove the common-phase conjectures for consecutive integers

**Points for this merged contribution** · 500 (solution)

[View upstream PR #712](https://github.com/Okidoki9903/unsolved-science/pull/712)

### ARXM-30194 · Disprove two-tile flip connectivity in Propp’s Problem 19

**Points for this merged contribution** · 500 (solution)

[View upstream PR #724](https://github.com/Okidoki9903/unsolved-science/pull/724)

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
