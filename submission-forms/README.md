# Unsolved Science submission forms

Each form opens one upstream pull request with a filled title and checklist. The submission record credits **@aghilliotti**. The site awards points after upstream review and merge.

## Ready to submit

### FORM-20408 · Exclude a proposed vertex of the four-dimensional torus coloring region

**Points if merged** · 500 (solution)

Refutes the proposed convex hull in §6 of the Leader collection. Every balanced four-dimensional torus colouring satisfies 80 p_R − 64 p_B ≤ 25 − 1/32^4, which excludes its proposed vertex (5/8,25/64). The proof also rules out independent exact r-covers on Z^m whenever r ≥ 2 and 2m+r is prime, including the first unresolved case (m,r)=(4,3) in Gray and Johnson's paper.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/form-20408-torus-prime-gap?expand=1&title=%5BFORM-20408%5D+Exclude+a+proposed+vertex+of+the+four-dimensional+torus+coloring+region&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20408%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20408%2Faghilliotti-torus-prime-gap.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+modular+arithmetic%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ARefutes+the+proposed+convex+hull+in+%C2%A76+of+the+Leader+collection.+Every+balanced+four-dimensional+torus+colouring+satisfies+80+p_R+%E2%88%92+64+p_B+%E2%89%A4+25+%E2%88%92+1%2F32%5E4%2C+which+excludes+its+proposed+vertex+%285%2F8%2C25%2F64%29.+The+proof+also+rules+out+independent+exact+r-covers+on+Z%5Em+whenever+r+%E2%89%A5+2+and+2m%2Br+is+prime%2C+including+the+first+unresolved+case+%28m%2Cr%29%3D%284%2C3%29+in+Gray+and+Johnson%27s+paper.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+explicit+positive+gap+disproves+the+proposed+convex+hull+in+Section+6%2C+including+in+the+asymptotic+region.+This+addresses+the+proposed+answer+to+Gray+and+Johnson%E2%80%99s+Question+10%3B+the+full+region+remains+to+be+determined.+The+proof+rules+out+the+independent+exact+cover+at+%284%2C3%29.+Python+and+Lean+check+the+finite+spectral+obstruction+for+all+14%2C641+modes.+The+periodicity+and+quantitative+gap+arguments+are+in+SOLUTION.md.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FFORM-20408%2Fartifacts%2Faghilliotti-torus-prime-gap%2FSpectrum.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20408-torus-prime-gap-form.md)

### ARXM-30037 · Prove Minkowski indecomposability of every FFS3 realization

**Points if merged** · 500 (solution)

Answers David Yost's FFS3 question in §3 of the VADU 2018 report. Every convex realization is Minkowski indecomposable. Five affine dependence relations on the polar's quadrilateral facets are independent by a sign contradiction around a five-cycle.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/arxm-30037-ffs3-indecomposable?expand=1&title=%5BARXM-30037%5D+Prove+Minkowski+indecomposability+of+every+FFS3+realization&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30037%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30037%2Faghilliotti-ffs3-indecomposable.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3+exact+integer+arithmetic%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+David+Yost%27s+FFS3+question+in+%C2%A73+of+the+VADU+2018+report.+Every+convex+realization+is+Minkowski+indecomposable.+Five+affine+dependence+relations+on+the+polar%27s+quadrilateral+facets+are+independent+by+a+sign+contradiction+around+a+five-cycle.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThis+answers+Yost%E2%80%99s+question+in+Section+3+of+the+VADU+report.+A+five-by-five+minor+has+fixed+nonzero+sign+for+every+convex+realization.+The+face+incidences+and+sign+argument+were+independently+checked+against+Figure+1%2C+with+exact+Python+and+Lean+certificates.+The+support-function+proof+extending+this+to+all+Minkowski+summands+is+in+proof.md.+Open+PR+%23842+addresses+Eberhard%E2%80%99s+different+Section+4+question+in+this+collection.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FARXM-30037%2Fartifacts%2Faghilliotti-ffs3-indecomposable%2FCertificate.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30037-ffs3-indecomposable-form.md)

### FORM-20333 · Disprove the graph-energy maximizer in Conjecture 5.13

**Points if merged** · 500 (solution)

Refutes Aouchiche, Caporossi and Hansen’s Conjecture 5.13. At 34 vertices and cycle rank five, attaching the hexagons to the four path vertices in counts (2,1,0,2) beats the proposed (3,0,0,2) maximizer by strictly more than 7871/500000 in adjacency energy. An analytic argument proves failure for every cycle rank r at least 256 at order 6r + 4, and for every r at least 400 at every conjectured order.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/form-20333-graph-energy-counterexamples?expand=1&title=%5BFORM-20333%5D+Disprove+the+graph-energy+maximizer+in+Conjecture+5.13&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20333%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20333%2Faghilliotti-graph-energy-counterexamples.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+arithmetic%2C+Lean+4.36.0%0A%0A%23%23%23+Summary%0ARefutes+Aouchiche%2C+Caporossi+and+Hansen%E2%80%99s+Conjecture+5.13.+At+34+vertices+and+cycle+rank+five%2C+attaching+the+hexagons+to+the+four+path+vertices+in+counts+%282%2C1%2C0%2C2%29+beats+the+proposed+%283%2C0%2C0%2C2%29+maximizer+by+strictly+more+than+7871%2F500000+in+adjacency+energy.+An+analytic+argument+proves+failure+for+every+cycle+rank+r+at+least+256+at+order+6r+%2B+4%2C+and+for+every+r+at+least+400+at+every+conjectured+order.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AAt+order+34+and+cycle+rank+five%2C+moving+one+hexagon+attachment+gives+a+certified+graph-energy+improvement+greater+than+7871%2F500000.+The+finite+counterexample+settles+the+conjecture.+The+verifier+computes+the+characteristic+polynomials+and+isolates+their+roots+by+rational+intervals%3B+a+separate+symbolic+computation+independently+reproduced+both+bounds.+Run+python+check.py+from+the+artifact+directory.+The+Lean+artifact+checks+the+bracket+arithmetic%2C+and+the+written+manuscript+also+constructs+infinite+families.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FFORM-20333%2Fartifacts%2Faghilliotti-graph-energy-counterexamples%2FPROOF.md%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20333-graph-energy-counterexamples-form.md)

### ARXM-30062 · Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4

**Points if merged** · 500 (solution)

Answers García's Question 4 in the negative through an explicit equivalent norm on real ℓ¹. The canonical normalized Schauder basis has Property (A) and is therefore 1-almost-greedy, yet a one-term Chebyshev greedy error of at least 16/15 exceeds an alternative error of 101/100.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/arxm-30062-almost-not-semigreedy?expand=1&title=%5BARXM-30062%5D+Disprove+equivalence+of+1-almost-greedy+and+1-semi-greedy+bases+in+Question+4&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30062%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30062%2Faghilliotti-almost-not-semigreedy.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3+exact+rational+arithmetic%0A%0A%23%23%23+Summary%0AAnswers+Garc%C3%ADa%27s+Question+4+in+the+negative+through+an+explicit+equivalent+norm+on+real+%E2%84%93%C2%B9.+The+canonical+normalized+Schauder+basis+has+Property+%28A%29+and+is+therefore+1-almost-greedy%2C+yet+a+one-term+Chebyshev+greedy+error+of+at+least+16%2F15+exceeds+an+alternative+error+of+101%2F100.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+explicit+norm+on+real+%E2%84%93%C2%B9+gives+an+infinite-dimensional+Banach-space+counterexample.+The+written+proof+establishes+Property+%28A%29+for+all+vectors.+For+the+stated+three-coordinate+witness+every+greedy+one-term+approximant+has+error+at+least+16%2F15%2C+and+an+explicit+alternative+has+exact+error+101%2F100.+Run+python3+verify.py+in+the+artifact+directory+to+reproduce+the+rational+calculations.+The+general+norm+and+Schauder-basis+arguments+are+in+PROOF.md+for+human+review.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FARXM-30062%2Fartifacts%2Faghilliotti-almost-not-semigreedy%2FPROOF.md%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30062-almost-not-semigreedy-form.md)

### FORM-21183 · Classify Coman’s four Fermat conjectures under both congruence conventions

**Points if merged** · 500 (solution)

Resolves Conjectures 21–24 of Coman's 2013 collection under both Fermat pseudoprime conventions. For the unshifted test a^n ≡ a used by the source examples, Conjectures 21–23 hold and both bases in Conjecture 24 work exactly when k is not 1 modulo p. For the exponent-minus-one test, 21 and 23 each have one exception, 22 holds, and 24 excludes residues 0, 1 and 2. Lean verifies both classifications and the examples that distinguish the conventions.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/form-21183-classify-fermat-conjectures?expand=1&title=%5BFORM-21183%5D+Classify+Coman%E2%80%99s+four+Fermat+conjectures+under+both+congruence+conventions&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21183%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-21183%2Faghilliotti-fermat-conjectures-21-24.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Mathlib+v4.36.0%0A%0A%23%23%23+Summary%0AResolves+Conjectures+21%E2%80%9324+of+Coman%27s+2013+collection+under+both+Fermat+pseudoprime+conventions.+For+the+unshifted+test+a%5En+%E2%89%A1+a+used+by+the+source+examples%2C+Conjectures+21%E2%80%9323+hold+and+both+bases+in+Conjecture+24+work+exactly+when+k+is+not+1+modulo+p.+For+the+exponent-minus-one+test%2C+21+and+23+each+have+one+exception%2C+22+holds%2C+and+24+excludes+residues+0%2C+1+and+2.+Lean+verifies+both+classifications+and+the+examples+that+distinguish+the+conventions.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+original+examples+use+the+congruence+a%5En+%E2%89%A1+a+modulo+n+even+for+noncoprime+bases.+Under+that+convention+Conjectures+21%E2%80%9323+hold+for+all+the+stated+inputs%2C+and+Conjecture+24+holds+exactly+when+k+is+not+1+modulo+p.+The+same+proof+package+separately+classifies+the+four+statements+under+the+alternative+exponent-minus-one+definition.+An+independent+exact+audit+checked+the+source+examples.+Reproduce+the+universal+classifications+with+python+tools%2Flean_check.py+--require-compile+on+the+listed+file.+Earlier+PR+%23668+concerns+Conjecture+19%2C+a+different+statement+in+the+book.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FFORM-21183%2Fartifacts%2Faghilliotti-fermat-conjectures-21-24%2FShiftedFermat.lean%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21183-fermat-conjectures-21-24-form.md)

### FORM-21036 · Classify metric dimension under positive edge weights and perturbations

**Points if merged** · 500 (solution)

Answers Geneson's weighted metric dimension questions in Section 3.2(2), (3), and (5). Metric dimension is invariant over positive edge weights exactly for paths. Exact dimension strata admit descriptions by rational polyhedral cones. A finite rational linear-programming procedure gives the critical perturbation radius and its attainment. A criterion using two disjoint connected sets characterizes the landmarks that resolve for every positive weighting.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/form-21036-weighted-metric-stability?expand=1&title=%5BFORM-21036%5D+Classify+metric+dimension+under+positive+edge+weights+and+perturbations&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21036%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-21036%2Faghilliotti-weighted-metric-stability.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+arithmetic%2C+Lean+4.36.0+%2F+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Geneson%27s+weighted+metric+dimension+questions+in+Section+3.2%282%29%2C+%283%29%2C+and+%285%29.+Metric+dimension+is+invariant+over+positive+edge+weights+exactly+for+paths.+Exact+dimension+strata+admit+descriptions+by+rational+polyhedral+cones.+A+finite+rational+linear-programming+procedure+gives+the+critical+perturbation+radius+and+its+attainment.+A+criterion+using+two+disjoint+connected+sets+characterizes+the+landmarks+that+resolve+for+every+positive+weighting.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThis+answers+Section+3.2%2C+Questions+%282%29%2C+%283%29%2C+and+%285%29%2C+for+connected+finite+simple+graphs.+Invariance+under+every+positive+weighting+characterizes+paths.+The+general+proof+describes+the+sets+of+weights+with+each+metric+dimension+and+gives+exact+perturbation+tests.+Lean+proves+the+path+characterization+for+a+singleton+resolving+an+unweighted+graph%3B+the+weighted+and+robustness+proofs+are+in+PROOF.md.+Run+python+check.py+in+the+artifact+directory+for+the+exact+finite+checks.+The+original+paper+describes+AI-assisted+question+generation+and+requests+independent+novelty+assessment.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FFORM-21036%2Fartifacts%2Faghilliotti-weighted-metric-stability%2FPROOF.md%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21036-weighted-metric-stability-form.md)

### ARXM-30020 · Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)

**Points if merged** · 500 (solution)

[PR #606](https://github.com/Okidoki9903/unsolved-science/pull/606) addresses Problem 3c under the same catalog ID. Separate credit for our Problem 3a(i) threshold is subject to the repository’s whole-ID rule.

Solves Holtz–Schneider Problem 3a for class (i). Every Holtz Toeplitz–Hessenberg matrix of order at most 27 is positive stable across the entire parameter interval 0<t<1. A_{28,13,1/5} is an unstable GKK tau-matrix, making 27 the sharp universal threshold for this family. Exact positivity certificates cover all 5,850 nontrivial symbolic Hurwitz minors below order 28, and independent exact elimination verifies the negative order-25 Hurwitz minor of the witness.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/arxm-30020-holtz-stability-threshold?expand=1&title=%5BARXM-30020%5D+Prove+the+sharp+order-27+stability+threshold+in+Holtz%E2%80%93Schneider+Problem+3a%28i%29&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30020%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30020%2Faghilliotti-holtz-stability-threshold.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+integer+and+rational+arithmetic%0A%0A%23%23%23+Summary%0ASolves+Holtz%E2%80%93Schneider+Problem+3a+for+class+%28i%29.+Every+Holtz+Toeplitz%E2%80%93Hessenberg+matrix+of+order+at+most+27+is+positive+stable+across+the+entire+parameter+interval+0%3Ct%3C1.+A_%7B28%2C13%2C1%2F5%7D+is+an+unstable+GKK+tau-matrix%2C+making+27+the+sharp+universal+threshold+for+this+family.+Exact+positivity+certificates+cover+all+5%2C850+nontrivial+symbolic+Hurwitz+minors+below+order+28%2C+and+independent+exact+elimination+verifies+the+negative+order-25+Hurwitz+minor+of+the+witness.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+result+determines+the+exact+threshold+for+the+specified+Toeplitz%E2%80%93Hessenberg+family+over+its+entire+parameter+range.+The+exact+verifier+checks+5%2C850+Hurwitz+minors+and+a+negative+minor+at+order+28.+Run+python3+verify.py+in+the+artifact+directory+and+compare+against+stability.csv.+PR+%23606+addresses+Problem+3c+under+the+same+catalog+ID.+This+submission+answers+the+distinct+Problem+3a%28i%29%3B+the+thresholds+for+classes+%28ii%29%E2%80%93%28iv%29+remain+open+here.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FARXM-30020%2Fartifacts%2Faghilliotti-holtz-stability-threshold%2Fverify.py%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30020-holtz-stability-threshold-form.md)

### FORM-20154 · Count marked standard Young tableaux in Han’s Problem 6.2

**Points if merged** · 500 (solution)

Answers the marked-standard-tableau enumeration in Han's Problem 6.2 with a Pfaffian coefficient formula of order at most n+1. Marked tableaux can be counted in polynomial time without partition enumeration. The proof extends to any additive hook statistic, including the full hook-length distribution of the distinguished cell. An exact implementation agrees with independent tableau corner recursion for all n through 12.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/form-20154-marked-tableaux-pfaffian?expand=1&title=%5BFORM-20154%5D+Count+marked+standard+Young+tableaux+in+Han%E2%80%99s+Problem+6.2&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20154%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FFORM-20154%2Faghilliotti-marked-tableaux-pfaffian.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact+integer+and+rational+arithmetic%0A%0A%23%23%23+Summary%0AAnswers+the+marked-standard-tableau+enumeration+in+Han%27s+Problem+6.2+with+a+Pfaffian+coefficient+formula+of+order+at+most+n%2B1.+Marked+tableaux+can+be+counted+in+polynomial+time+without+partition+enumeration.+The+proof+extends+to+any+additive+hook+statistic%2C+including+the+full+hook-length+distribution+of+the+distinguished+cell.+An+exact+implementation+agrees+with+independent+tableau+corner+recursion+for+all+n+through+12.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5B+%5D+Scripts%2C+proofs+and+evidence+live+under+%60submissions%2Fsolutions%2F%3CID%3E%2Fartifacts%2F%60+or+%60submissions%2Fgraveyard%2F%3CID%3E%2Fartifacts%2F%60+%28never+a+top-level+%60artifacts%2F%60+folder%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5Bx%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5Bx%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5B+%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThis+answers+the+first+question+in+Problem+6.2+with+a+Pfaffian+coefficient+formula+of+order+at+most+n%2B1+and+an+exact+polynomial-time+evaluation.+The+separate+question+about+the+multiplicative+hook+generating+series+remains+open+here.+The+proof+gives+the+identity+for+every+n+using+the+beta-number+hook+identity+and+a+discrete+Pfaffian+expansion.+Run+python+verify.py+--max-n+12+from+the+artifact+directory+to+compare+with+independent+corner+recursion.+The+general+identity+is+presented+as+an+algebraic+proof+for+maintainer+review.%0A%0ALocal+repository+checks+passed.+No+problem-specific+machine+verifier+is+registered.%0A%0AProof+file+at+%60submissions%2Fsolutions%2FFORM-20154%2Fartifacts%2Faghilliotti-marked-tableaux-pfaffian%2FSOLUTION.md%60.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20154-marked-tableaux-pfaffian-form.md)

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
