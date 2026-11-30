# Unsolved Science submission forms

Each form opens one upstream pull request with a filled title and checklist. The submission record credits **@aghilliotti**. The site awards points after upstream review and merge.

## Ready to submit

### ARXC-30142 · Certify exact distances for four cases of the binary BCH family

**Points if merged** · 40 (reduction)

For the binary narrow-sense BCH family of length n_s=2^(2s)+2^s+1 and designed distance five, exact sparse certificates give minimum distance five on the infinite subfamilies s=rt for r in {7,9,11} and 3 not dividing t. An exhaustive pair-syndrome certificate gives exact [4161,4125,6] at s=6. These cases extend the parameter coverage of the cited paper's Section III-B.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/arxc-30142-bch-cubic-norm-distance?expand=1&title=%5BARXC-30142%5D+Certify+exact+distances+for+four+cases+of+the+binary+BCH+family&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+reduction%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30142%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXC-30142%2Faghilliotti-bch-cubic-norm-distance.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+and+C%2B%2B17+exact+finite-field+arithmetic%2C+SymPy+1.14+independent+certificate+check%0A%0A%23%23%23+Summary%0AFor+the+binary+narrow-sense+BCH+family+of+length+n_s%3D2%5E%282s%29%2B2%5Es%2B1+and+designed+distance+five%2C+exact+sparse+certificates+give+minimum+distance+five+on+the+infinite+subfamilies+s%3Drt+for+r+in+%7B7%2C9%2C11%7D+and+3+not+dividing+t.+An+exhaustive+pair-syndrome+certificate+gives+exact+%5B4161%2C4125%2C6%5D+at+s%3D6.+These+cases+extend+the+parameter+coverage+of+the+cited+paper%27s+Section+III-B.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5B+%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5B+%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5Bx%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0ATwo+independent+finite-field+implementations+check+the+weight-five+supports+at+s%3D7%2C9%2C11.+At+s%3D6%2C+a+full+pair-syndrome+enumeration+and+an+independent+cyclic+triple-orbit+enumeration+exclude+weight+five%2C+and+a+weight-six+witness+attains+the+bound.+BCH-DISTANCES.md+gives+the+transfer+proof+and+reproduction+commands.+The+general+family+remains+open.%0A%0ACredited+contributor%3A+%40aghilliotti.%0A)**

### MATH-10261 · Determine the minimum order of a line-graph counterexample

**Points if merged** · 40 (reduction)

Sharpens the published counterexamples to the line-graph question by proving that the minimum root order is 10. An explicit 18-edge witness has a word-representable line graph and a non-word-representable root. Exhaustive searches in two encodings exclude every smaller order.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/math-10261-ten-vertex-line-graph?expand=1&title=%5BMATH-10261%5D+Determine+the+minimum+order+of+a+line-graph+counterexample&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+reduction%0A-+%2A%2AProblem%3A%2A%2A+MATH-10261%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FMATH-10261%2Faghilliotti-ten-vertex-line-graph.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+nauty+2.9.1%2C+PySAT+and+exhaustive+exact+orientation+checks%0A%0A%23%23%23+Summary%0ASharpens+the+published+counterexamples+to+the+line-graph+question+by+proving+that+the+minimum+root+order+is+10.+An+explicit+18-edge+witness+has+a+word-representable+line+graph+and+a+non-word-representable+root.+Exhaustive+searches+in+two+encodings+exclude+every+smaller+order.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5B+%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5B+%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5Bx%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+earlier+literature+supplies+examples+starting+at+11+vertices.+The+new+10-vertex+graph+and+its+line+order+have+a+standalone+checker.+Two+exact+lower-bound+censuses+through+order+nine+agree%2C+and+independent+directed-path+enumeration+excluded+all+3%2C628%2C800+vertex+orders+on+the+10-vertex+root.+This+is+submitted+as+a+strengthening+of+the+published+result.%0A%0ACredited+contributor%3A+%40aghilliotti.%0A)**

### ARXM-30043 · Verify separable permutation Möbius extrema through length 14

**Points if merged** · 40 (reduction)

Extends the exhaustive verification of the numerical part of Conjecture 30 on Möbius extrema for separable permutations from upper length 10 to 14. At lengths 11, 12, 13, and 14 the signed maxima and absolute maxima are 35, 56, 84, and 126. An exact wedge formula gives explicit witnesses. The global upper bound for larger lengths remains open.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/arxm-30043-separable-mobius-census?expand=1&title=%5BARXM-30043%5D+Verify+separable+permutation+M%C3%B6bius+extrema+through+length+14&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+reduction%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30043%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FARXM-30043%2Faghilliotti-separable-mobius-census.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+C%2B%2B17+and+Python+exact+integer+enumeration%0A%0A%23%23%23+Summary%0AExtends+the+exhaustive+verification+of+the+numerical+part+of+Conjecture+30+on+M%C3%B6bius+extrema+for+separable+permutations+from+upper+length+10+to+14.+At+lengths+11%2C+12%2C+13%2C+and+14+the+signed+maxima+and+absolute+maxima+are+35%2C+56%2C+84%2C+and+126.+An+exact+wedge+formula+gives+explicit+witnesses.+The+global+upper+bound+for+larger+lengths+remains+open.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5B+%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5B+%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5Bx%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+census+reproduces+maxima+35%2C+56%2C+84+and+126+at+lengths+11+through+14.+A+separate+incidence-inversion+implementation+checked+all+2%2C041%2C454%2C078+intervals+at+length+12%2C+and+direct+recurrence+checks+verify+the+extremal+witnesses.+This+advances+the+numerical+part+of+Conjecture+30%3B+the+global+upper+bound+remains+open.%0A%0ACredited+contributor%3A+%40aghilliotti.%0A)**

### MATH-10162 · Certify the 499-triangle bound for every single-line replacement

**Points if merged** · 40 (reduction)

An exact sweep proves that replacing any one line of King's 40-line, 499-triangle arrangement cannot increase its triangle count. The check covers all real replacement lines, including concurrent, vertical and parallel cases, and reduces the local search to finite slope and intercept classes.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:submit/math-10162-kobon-40-single-replacement?expand=1&title=%5BMATH-10162%5D+Certify+the+499-triangle+bound+for+every+single-line+replacement&body=%3C%21--+Thanks+for+contributing%21+One+contribution+per+PR+keeps+review+fast.+--%3E%0A%0A%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+reduction%0A-+%2A%2AProblem%3A%2A%2A+MATH-10162%0A-+%2A%2ASubmission+file%3A%2A%2A+%60submissions%2Fsolutions%2FMATH-10162%2Faghilliotti-kobon-40-single-replacement.json%60%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+C%2B%2B17+with+GMP+exact+rational+arithmetic%2C+Python+exact+geometry%0A%0A%23%23%23+Summary%0AAn+exact+sweep+proves+that+replacing+any+one+line+of+King%27s+40-line%2C+499-triangle+arrangement+cannot+increase+its+triangle+count.+The+check+covers+all+real+replacement+lines%2C+including+concurrent%2C+vertical+and+parallel+cases%2C+and+reduces+the+local+search+to+finite+slope+and+intercept+classes.%0A%0A%23%23+Checklist+%28all+PRs%29%0A%0A-+%5Bx%5D+The+file+was+created+with+%60python+tools%2Funsolved.py+submit-init%60+or+%60graveyard-add%60%2C+or+follows+%60submissions%2FREADME.md%60+exactly.%0A-+%5Bx%5D+%60python+tools%2Funsolved.py+check+%3Cmy+file%3E%60+passes+locally.%0A-+%5Bx%5D+I+only+used+my+public+GitHub+handle+%28no+real+name%2C+email+or+other+personal+data%29.%0A-+%5Bx%5D+I+read+the+problem%27s+brief+%28%60python+tools%2Funsolved.py+brief+%3CID%3E%60%29+and+its+known+dead+ends.%0A-+%5Bx%5D+This+PR+does+not+modify+%60verifiers%2F%60%2C+%60tools%2F%60%2C+%60scripts%2F%60%2C+%60schemas%2F%60+or+%60.github%2F%60+%28or+I+explain+why+below%29.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5B+%5D+The+verifier+input+is+in+%60payload%60+%28or+a+%60.json%60+%60artifact_file%60%29+and+the+registered+verifier+accepts+it.%0A-+%5B+%5D+For+a+%60solution%60%3A+the+verifier+reports+%60record_status%3A+new_record%60+%28when+it+tracks+records%29%2C+or+I+explain+why+the+claim+solves+the+open+problem.%0A-+%5B+%5D+For+a+%60milestone%60%3A+the+result+meets+the+milestone%27s+stated+criteria.%0A-+%5B+%5D+I+did+not+exploit+an+underspecified+definition+%28anti-loophole+rule%29.+If+I+found+one%2C+I+filed+a+spec+audit+instead.%0A%0A%23%23%23+Spec+audit%0A-+%5B+%5D+%60spec_issue.loophole%60+shows+a+concrete+way+to+satisfy+the+current+wording+without+solving+the+problem.%0A-+%5B+%5D+%60spec_issue.proposed_fix%60+gives+exact+replacement+wording+or+an+extra+check.%0A%0A%23%23%23+Reduction%0A-+%5Bx%5D+%60reduction.argument%60+is+complete+enough+for+a+maintainer+to+check+step+by+step.%0A%0A%23%23%23+Dead+end%0A-+%5B+%5D+%60reason%60+gives+the+exact+mathematical%2C+physical+or+empirical+reason+the+approach+fails%2C+with+a+reference+if+possible.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+finite+rational+sweep+covers+all+40+possible+deletions+in+King%E2%80%99s+published+arrangement%2C+including+critical+slopes%2C+parallel+lines+and+vertical+lines.+Each+deletion+has+maximum+499.+The+bundle+includes+the+pinned+numerical+input%2C+offline+reproduction%2C+row-by-row+counts+and+independent+small-case+checks.+This+is+a+local+optimality+result%3B+the+global+40-line+maximum+remains+open.%0A%0ACredited+contributor%3A+%40aghilliotti.%0A)**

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
