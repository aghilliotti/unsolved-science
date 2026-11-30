# Unsolved Science submission forms

Each primary link fills in one upstream pull request’s title and description. Use the short link and copy block if needed. The submission record credits **@aghilliotti**. The site awards points after upstream review and merge.

Use the ready-to-submit table for current forms. Earlier links for held entries may be stale while their evidence is reviewed against the problem-specific requirements.

[Ready-to-submit table (65)](ready-to-submit.md) · [Other open upstream PRs (7)](upstream-pr-directory.md)

[Source audits (1)](ready-to-submit.md#source-audits)

## Ready to submit

### FORM-22035 · Solution: Refute the arbitrary-regular QAOA large-loop conjecture

**Points if merged** · 500 (solution)

We reran Binkowski’s Arb certificate for Theorem 8 from the pinned source. It covered 3,237,923 boxes, accepted 13,024 near-peak boxes and reproduced a uniform loss of at least 0.0029209162022571854, exceeding 1/400. [Certificate source](https://github.com/MarkAureli/wl-counterexample/tree/5f74aa9bbf605c6f1b569d9896f6c92a2420fd41)

Refutes the arbitrary-regular large-loop conjecture at depth two. A finite disconnected bipartite 9-regular graph has optimized QAOA approximation ratio strictly below the tree optimum.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-22035-qaoa-large-loop-mixture?expand=1&title=%5BFORM-22035%5D+Solution%3A+Refute+the+arbitrary-regular+QAOA+large-loop+conjecture&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-22035%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-22035%2Faghilliotti-qaoa-large-loop-mixture.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0ARefutes+the+arbitrary-regular+large-loop+conjecture+at+depth+two.+A+finite+disconnected+bipartite+9-regular+graph+has+optimized+QAOA+approximation+ratio+strictly+below+the+tree+optimum.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+in+the+artifact+folder.+Binkowski+Thm.+8+supplies+uniform+loss.+Our+exact+check+proves+the+separate+tree+lower+bound.+Lean+checks+the+mixture.+Connected+and+cubic+versions+remain+open.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-22035-qaoa-large-loop-mixture-form.md)

### FORM-20376 · Solution: Exact Lp Poisson complement norms at every radius

**Points if merged** · 500 (solution)

[PR #1803](https://github.com/Okidoki9903/unsolved-science/pull/1803) audits the separate zero-mode Hardy norm. This result gives the Poisson complement operator norm.

For every 1<p<∞ and every Poisson radius, the Lᵖ norm of I−Pᵣ is exactly Cₚ. The manuscript also proves the Hardy compact-approximation equality asked after Problem 5.5.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20376-poisson-complement-norm?expand=1&title=%5BFORM-20376%5D+Solution%3A+Exact+Lp+Poisson+complement+norms+at+every+radius&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20376%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20376%2Faghilliotti-poisson-complement-norm.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36.0%2C+Mathlib%0A%0A%23%23%23+Summary%0AFor+every+1%3Cp%3C%E2%88%9E+and+every+Poisson+radius%2C+the+L%E1%B5%96+norm+of+I%E2%88%92P%E1%B5%A3+is+exactly+C%E2%82%9A.+The+manuscript+also+proves+the+Hardy+compact-approximation+equality+asked+after+Problem+5.5.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Named+source+question+addressed+in+its+domain.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20376%2Fartifacts%2Faghilliotti-poisson-complement-norm%2FKernelBounds.lean%60.+Lean+proves+the+exact+L%E1%B5%96+norm+equality+with+the+mean+complement%2C+identified+with+C%E2%82%9A+in+Eq.+%281.5%29.+The+Hardy+comparison+is+written.+%231803+audits+the+distinct+zero-mode+Hardy+norm.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20376-poisson-complement-norm-form.md)

### FORM-21747 · Solution: A non-sequentially-cancelable subspace at the endpoint

**Points if merged** · 500 (solution)

Answers Question 5.6 affirmatively. Every infinite-dimensional closed subspace of class A_D contains a closed complemented copy of c0 and a sequence tending to 1 on which each of its nonzero functions is eventually nonvanishing.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21747-endpoint-nsc?expand=1&title=%5BFORM-21747%5D+Solution%3A+A+non-sequentially-cancelable+subspace+at+the+endpoint&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21747%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21747%2Faghilliotti-endpoint-nsc.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Question+5.6+affirmatively.+Every+infinite-dimensional+closed+subspace+of+class+A_D+contains+a+closed+complemented+copy+of+c0+and+a+sequence+tending+to+1+on+which+each+of+its+nonzero+functions+is+eventually+nonvanishing.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21747%2Fartifacts%2Faghilliotti-endpoint-nsc%2FNSC.lean%60.+Question+5.6.+Lean+derives+the+required+closed+infinite-dimensional+subspace+from+the+local+equicontinuity+in+the+source%E2%80%99s+Theorem+5.5%282%29.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-21747-endpoint-nsc-form.md)

### ARXM-30117 · Solution: No bounded bilateral orbit for an overcomplete rectangular Gabor frame

**Points if merged** · 500 (solution)

[PR #1290](https://github.com/Okidoki9903/unsolved-science/pull/1290) audits the truncated catalog abstract. This result answers the bilateral P1-a and later P3.

No overcomplete rectangular Gabor frame on complex L²(ℝ) can be ordered as a bilateral orbit of a bounded linear operator, including rational lattice densities.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30117-bilateral-gabor-orbit?expand=1&title=%5BARXM-30117%5D+Solution%3A+No+bounded+bilateral+orbit+for+an+overcomplete+rectangular+Gabor+frame&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30117%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXM-30117%2Faghilliotti-bilateral-gabor-orbit.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36+with+pinned+Mathlib%0A%0A%23%23%23+Summary%0ANo+overcomplete+rectangular+Gabor+frame+on+complex+L%C2%B2%28%E2%84%9D%29+can+be+ordered+as+a+bilateral+orbit+of+a+bounded+linear+operator%2C+including+rational+lattice+densities.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FARXM-30117%2Fartifacts%2Faghilliotti-bilateral-gabor-orbit%2FGaborBilateral.lean%60.+Pinned+Lean+checks+the+literal+bilateral+Gabor+question+%28P1-a+and+later+P3%29.+Corso+covers+special+cases.+The+one-sided+case+is+due+to+Christensen%E2%80%93Hasannasab%E2%80%93Philipp.+%231290+is+a+source+audit.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](ARXM-30117-bilateral-gabor-orbit-form.md)

### FORM-20163 · Solution: Ebanks Problem 3.7 and Conjecture 3.8 on opposite powers

**Points if merged** · 500 (solution)

Ebanks’s Problem 3.7 and Conjecture 3.8 follow from a classification of additive maps linked by unequal opposite powers over every characteristic-zero field, together with the published sign and equal-power cases.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20163-opposite-power-additive-maps?expand=1&title=%5BFORM-20163%5D+Solution%3A+Ebanks+Problem+3.7+and+Conjecture+3.8+on+opposite+powers&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20163%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20163%2Faghilliotti-opposite-power-additive-maps.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AEbanks%E2%80%99s+Problem+3.7+and+Conjecture+3.8+follow+from+a+classification+of+additive+maps+linked+by+unequal+opposite+powers+over+every+characteristic-zero+field%2C+together+with+the+published+sign+and+equal-power+cases.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20163%2Fartifacts%2Faghilliotti-opposite-power-additive-maps%2FDerivations.lean%60.+Lean+proves+the+exact+unequal-power+classification.+Written+proof+credits+Halter%E2%80%93Koch+and+Ebanks+for+equal+powers+and+other+sign+cases.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20163-opposite-power-additive-maps-form.md)

### FORM-20301 · Solution: Unbounded exponent for balanced bicliques

**Points if merged** · 500 (solution)

Answers Marx's fixed-exponent biclique question on p. 4 negatively. For each s at least 2, an algebraic construction gives a fixed k and arbitrarily large K(k,k+1)-free bipartite graphs with at least c(s) times n^s copies of K(k,k). Includes a general proof, exact finite replay, and supplemental Lean for the blowup.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20301-unbounded-biclique-exponent?expand=1&title=%5BFORM-20301%5D+Solution%3A+Unbounded+exponent+for+balanced+bicliques&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20301%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20301%2Faghilliotti-unbounded-biclique-exponent.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+3%0A%0A%23%23%23+Summary%0AAnswers+Marx%27s+fixed-exponent+biclique+question+on+p.+4+negatively.+For+each+s+at+least+2%2C+an+algebraic+construction+gives+a+fixed+k+and+arbitrarily+large+K%28k%2Ck%2B1%29-free+bipartite+graphs+with+at+least+c%28s%29+times+n%5Es+copies+of+K%28k%2Ck%29.+Includes+a+general+proof%2C+exact+finite+replay%2C+and+supplemental+Lean+for+the+blowup.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AMarx%27s+fixed-exponent+question+on+p.+4.+The+general+finite-field+proof+credits+Bukh+and+Chen%E2%80%93Liu%E2%80%93Yang%E2%80%93Ye.+Run+python3+verify.py+for+the+exact+finite+example.+Supplemental+Lean+checks+the+blowup+step.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20301-unbounded-biclique-exponent-form.md)

### FORM-20489 · Solution: Six-point quasi-contraction with no fixed point

**Points if merged** · 500 (solution)

Six points and two-element images refute §2 at coefficient 4/5. Lean proves the exact five-term all-pairs Hausdorff statement fails.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20489-small-quasi-contraction?expand=1&title=%5BFORM-20489%5D+Solution%3A+Six-point+quasi-contraction+with+no+fixed+point&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20489%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20489%2Faghilliotti-small-quasi-contraction.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Z3%2C+Python+3%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ASix+points+and+two-element+images+refute+%C2%A72+at+coefficient+4%2F5.+Lean+proves+the+exact+five-term+all-pairs+Hausdorff+statement+fails.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Named+source+question+addressed+in+the+stated+domain.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20489%2Fartifacts%2Faghilliotti-small-quasi-contraction%2FQuasiCounterexample.lean%60.+Lu+et+al.+give+a+positive+subrange+and+a+cyclic+example.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20489-small-quasi-contraction-form.md)

### FORM-20180 · Solution: Classify the MA-group of every cyclic group

**Points if merged** · 500 (solution)

Classifies the MA-group of every finite and infinite cyclic group, answering the first open problem of Shtawzen's paper. At order 15 the MA-group has 225 elements, whereas the printed formula gives 15.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20180-cyclic-power-map-groups-reviewed?expand=1&title=%5BFORM-20180%5D+Solution%3A+Classify+the+MA-group+of+every+cyclic+group&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20180%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20180%2Faghilliotti-cyclic-power-map-groups.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AClassifies+the+MA-group+of+every+finite+and+infinite+cyclic+group%2C+answering+the+first+open+problem+of+Shtawzen%27s+paper.+At+order+15+the+MA-group+has+225+elements%2C+whereas+the+printed+formula+gives+15.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+every+map+through+order+six+and+cyclic+factors+through+order+60.+The+proof+credits+Pettet+and+keeps+the+constant-map+factor.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20180-cyclic-power-map-groups-form.md)

### FORM-21250 · Solution: Nonrealizable defective chromatic sequences

**Points if merged** · 500 (solution)

Answers Question 1 in Section 5 negatively. For every r at least 64 the (4,r)-basic sequence satisfies the published necessary conditions but cannot occur. A local-lemma recoloring proves the universal obstruction. Exact rational checks and supplemental Lean verify the numeric criterion and sequence admissibility.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21250-defective-chromatic-sequences?expand=1&title=%5BFORM-21250%5D+Solution%3A+Nonrealizable+defective+chromatic+sequences&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21250%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21250%2Faghilliotti-defective-chromatic-sequences.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+3%0A%0A%23%23%23+Summary%0AAnswers+Question+1+in+Section+5+negatively.+For+every+r+at+least+64+the+%284%2Cr%29-basic+sequence+satisfies+the+published+necessary+conditions+but+cannot+occur.+A+local-lemma+recoloring+proves+the+universal+obstruction.+Exact+rational+checks+and+supplemental+Lean+verify+the+numeric+criterion+and+sequence+admissibility.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFull+written+proof+for+%C2%A75+Q1.+Q2+is+the+separate+r%3D4+instance.+Run+python3+verify.py.+Supplemental+Lean+checks+admissibility+and+the+exact+criterion+uniformly.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-21250-defective-chromatic-sequences-form.md)

### FORM-21879 · Solution: Compact Q-groups and the pro-2 Fitting quotient

**Points if merged** · 500 (solution)

[PR #2046](https://github.com/Okidoki9903/unsolved-science/pull/2046) is a merged specification audit recommending archival. It added an audit record without changing catalog status or answering Russo’s Problem 4.

Answers Russo's Problem 4. Every compact Q-group of exponent p^e is finite nilpotent, with order at most p^(2e) and a trivial Fitting quotient. For the extension in Problem 4(ii), the same breadth bounds imply solvability, but a pro-2 glide-reflection example has Fitting quotient C2 x C2.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21879-compact-q-breadth?expand=1&title=%5BFORM-21879%5D+Solution%3A+Compact+Q-groups+and+the+pro-2+Fitting+quotient&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21879%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21879%2Faghilliotti-compact-q-breadth.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%2C+Python+3%0A%0A%23%23%23+Summary%0AAnswers+Russo%27s+Problem+4.+Every+compact+Q-group+of+exponent+p%5Ee+is+finite+nilpotent%2C+with+order+at+most+p%5E%282e%29+and+a+trivial+Fitting+quotient.+For+the+extension+in+Problem+4%28ii%29%2C+the+same+breadth+bounds+imply+solvability%2C+but+a+pro-2+glide-reflection+example+has+Fitting+quotient+C2+x+C2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify_glide.py%60.+Lean+proves+the+finite-exponent+clause+via+Haar+measure.+The+written+extension+credits+Shalev+and+checks+the+pro-2+counterexample%2C+with+Lean+algebra+support.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-21879-compact-q-breadth-form.md)

### FORM-20430 · Solution: Closure of Seddik's adjoint norm comparison

**Points if merged** · 500 (solution)

[PR #2030](https://github.com/Okidoki9903/unsolved-science/pull/2030) is a merged specification audit recommending archival. It added an audit record without changing catalog status or answering Seddik’s Problem 3.

Classifies Seddik's Problem 3, equation (20). The inequality holds for every bounded test operator exactly when the invertible operator is a nonzero complex scalar multiple of a unitary or self-adjoint operator.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20430-adjoint-norm-comparison?expand=1&title=%5BFORM-20430%5D+Solution%3A+Closure+of+Seddik%27s+adjoint+norm+comparison&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20430%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20430%2Faghilliotti-adjoint-norm-comparison.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AClassifies+Seddik%27s+Problem+3%2C+equation+%2820%29.+The+inequality+holds+for+every+bounded+test+operator+exactly+when+the+invertible+operator+is+a+nonzero+complex+scalar+multiple+of+a+unitary+or+self-adjoint+operator.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20430%2Fartifacts%2Faghilliotti-adjoint-norm-comparison%2FSeddikComparison.lean%60.+Lean+proves+Eq.+%2820%29+in+both+directions+on+arbitrary+complex+Hilbert+spaces.+Earlier+classifications%2C+including+Seddik%27s+%2819%29%2C+are+credited.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20430-adjoint-norm-comparison-form.md)

### FORM-20778 · Solution: A rational pole plus VMOA defeats the Hardy spectral test

**Points if merged** · 500 (solution)

A rational-pole plus VMOA symbol refutes the printed sufficiency in Aleman’s Problem 1. The exponential test misses every nonzero spectral boundary point, and the family postpones the first failed Hardy inverse iterate of 1 to any prescribed depth.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20778-hardy-spectral-boundary?expand=1&title=%5BFORM-20778%5D+Solution%3A+A+rational+pole+plus+VMOA+defeats+the+Hardy+spectral+test&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20778%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20778%2Faghilliotti-hardy-spectral-boundary.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AA+rational-pole+plus+VMOA+symbol+refutes+the+printed+sufficiency+in+Aleman%E2%80%99s+Problem+1.+The+exponential+test+misses+every+nonzero+spectral+boundary+point%2C+and+the+family+postpones+the+first+failed+Hardy+inverse+iterate+of+1+to+any+prescribed+depth.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20778%2Fartifacts%2Faghilliotti-hardy-spectral-boundary%2FBoundary.lean%60.+Aleman+p.+140.+The+2009+Bergman+example+and+2012+Hardy+criterion+already+imply+generic+failure.+Boundary.lean+checks+this+rational-pole+plus+VMOA+witness.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20778-hardy-spectral-boundary-form.md)

### FORM-21832 · Solution: A missing cohomology dimension on the resolved conifold

**Points if merged** · 500 (solution)

[PR #1858](https://github.com/Okidoki9903/unsolved-science/pull/1858) audits Question 8. This result gives the universal Question 22 rank formula.

Answers Question 22 for rank-two bundles with c1=0 on the resolved conifold. Splitting type two has exactly the h¹(End E) values 6, 7, 9 and 10, excluding the numerically admissible value 8 in the whole rank-two class. With rank and Chern class unrestricted, split bundles realize every nonnegative value.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21832-conifold-cohomology?expand=1&title=%5BFORM-21832%5D+Solution%3A+A+missing+cohomology+dimension+on+the+resolved+conifold&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21832%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21832%2Faghilliotti-conifold-cohomology.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%2C+Python+3%0A%0A%23%23%23+Summary%0AAnswers+Question+22+for+rank-two+bundles+with+c1%3D0+on+the+resolved+conifold.+Splitting+type+two+has+exactly+the+h%C2%B9%28End+E%29+values+6%2C+7%2C+9+and+10%2C+excluding+the+numerically+admissible+value+8+in+the+whole+rank-two+class.+With+rank+and+Chern+class+unrestricted%2C+split+bundles+realize+every+nonnegative+value.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify_cech.py%60.+Question+22%2C+p.+423.+Lean+proves+the+full+finite+rank+formula.+The+manuscript+gives+its+geometric+reduction+and+credits+K%C3%B6ppe%E2%80%99s+four+prior+examples.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-21832-conifold-cohomology-form.md)

### FORM-20272 · Solution: A polynomial algorithm for free-neighbor pairing

**Points if merged** · 500 (solution)

Answers Baogang Xu's Problem 3.1 affirmatively. Gallai–Edmonds decomposition and an integral capacitated flow compute r(G) over all maximum matchings in polynomial time and recover a matching and disjoint pairs attaining the value. Includes a general proof, a standalone solver, an exact independent exhaustive comparator, and supplementary Lean lemmas.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20272-free-neighbor-pairing-v2?expand=1&title=%5BFORM-20272%5D+Solution%3A+A+polynomial+algorithm+for+free-neighbor+pairing&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20272%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20272%2Faghilliotti-free-neighbor-pairing.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Python+3%0A%0A%23%23%23+Summary%0AAnswers+Baogang+Xu%27s+Problem+3.1+affirmatively.+Gallai%E2%80%93Edmonds+decomposition+and+an+integral+capacitated+flow+compute+r%28G%29+over+all+maximum+matchings+in+polynomial+time+and+recover+a+matching+and+disjoint+pairs+attaining+the+value.+Includes+a+general+proof%2C+a+standalone+solver%2C+an+exact+independent+exhaustive+comparator%2C+and+supplementary+Lean+lemmas.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AXu%27s+Problem+3.1.+The+manuscript+credits+Xu%E2%80%93Yu%27s+earlier+existential+objective+and+proves+the+flow+equivalence.+Run+python3+verify.py.+Lean+checks+supporting+lemmas.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20272-free-neighbor-pairing-form.md)

### FORM-21245 · Solution: Disprove Dirichlet uniqueness with positive variable couplings

**Points if merged** · 500 (solution)

[PR #1865](https://github.com/Okidoki9903/unsolved-science/pull/1865) audits the separate Radon-transform Problem 1. This result disproves elliptic uniqueness in Problem 2.

Answers Ramm's Problem 2 negatively. Two strictly positive self-adjoint elliptic Dirichlet operators with smooth positive variable couplings admit a nonzero solution on a solid torus.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21245-elliptic-uniqueness?expand=1&title=%5BFORM-21245%5D+Solution%3A+Disprove+Dirichlet+uniqueness+with+positive+variable+couplings&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21245%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21245%2Faghilliotti-elliptic-uniqueness.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Ramm%27s+Problem+2+negatively.+Two+strictly+positive+self-adjoint+elliptic+Dirichlet+operators+with+smooth+positive+variable+couplings+admit+a+nonzero+solution+on+a+solid+torus.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+check_certificate.py+in+the+artifact+folder.+Exact+rational+Fourier+and+transverse+identities+pass.+Ramm+2009+Problem+2+and+the+2025+variable-coupling+question+are+answered.+%231865+audits+Radon+Problem+1.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-21245-elliptic-uniqueness-form.md)

### FORM-20648 · Solution: Right-projection-preserving embedding for every weakly Rickart star ring

**Points if merged** · 500 (solution)

[PR #1145](https://github.com/Okidoki9903/unsolved-science/pull/1145) audits the unitification scope. This result proves the embedding criterion.

Answers Berberian's question. Every weakly Rickart star ring embeds in a Rickart star ring preserving right projections.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20648-rickart-embedding?expand=1&title=%5BFORM-20648%5D+Solution%3A+Right-projection-preserving+embedding+for+every+weakly+Rickart+star+ring&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20648%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20648%2Faghilliotti-rickart-embedding.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36+with+pinned+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Berberian%27s+question.+Every+weakly+Rickart+star+ring+embeds+in+a+Rickart+star+ring+preserving+right+projections.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20648%2Fartifacts%2Faghilliotti-rickart-embedding%2FRickartEmbedding.lean%60.+Pinned+Lean+verifies+the+full+RP-preserving+embedding.+Thakare%E2%80%93Waphare+p.+189+states+the+unrestricted+question.+More+et+al.+%282025%29%2C+Thm.+2.9%2C+uses+scalar+hypotheses.+%231145+is+a+spec+audit.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20648-rickart-embedding-form.md)

### FORM-20128 · Solution: Refute the convex-partition variance bound in Conjecture 26

**Points if merged** · 500 (solution)

[PR #1803](https://github.com/Okidoki9903/unsolved-science/pull/1803) audits Theorems 15–16 on log-concave diameter isoperimetry. This result disproves the distinct Conjecture 26.

Disproves Vempala’s 2010 Conjecture 26. A finite convex partition of each product exponential law or uniform simplex in dimension 2n amplifies mean largest conditional variance by at least H(2n)^2/6.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20128-convex-partition-variance?expand=1&title=%5BFORM-20128%5D+Solution%3A+Refute+the+convex-partition+variance+bound+in+Conjecture+26&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20128%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20128%2Faghilliotti-convex-partition-variance.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0ADisproves+Vempala%E2%80%99s+2010+Conjecture+26.+A+finite+convex+partition+of+each+product+exponential+law+or+uniform+simplex+in+dimension+2n+amplifies+mean+largest+conditional+variance+by+at+least+H%282n%29%5E2%2F6.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Written+proof+identifies+the+laws.+Lean+checks+the+cells%2C+moments+and+divergence.+Chapter+22+uses+fixed-pair+splits.+Ordinary+KLS+is+separate.+%231803+audits+Thms+15%E2%80%9316.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20128-convex-partition-variance-form.md)

### FORM-20777 · Solution: Compact perturbations of D-symmetric operators are not norm closed

**Points if merged** · 500 (solution)

Answers the norm-closure question negatively. The zero-first-weight limit of infinite-multiplicity D-symmetric shifts has an adjoint-derivation block that no compact perturbation can remove. An additional square-zero partial isometry has exact distance 1/2 from the set.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20777-compact-perturbations-of-d-symmetric-operators?expand=1&title=%5BFORM-20777%5D+Solution%3A+Compact+perturbations+of+D-symmetric+operators+are+not+norm+closed&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20777%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20777%2Faghilliotti-compact-perturbations-of-d-symmetric-operators.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AAnswers+the+norm-closure+question+negatively.+The+zero-first-weight+limit+of+infinite-multiplicity+D-symmetric+shifts+has+an+adjoint-derivation+block+that+no+compact+perturbation+can+remove.+An+additional+square-zero+partial+isometry+has+exact+distance+1%2F2+from+the+set.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20777%2Fartifacts%2Faghilliotti-compact-perturbations-of-d-symmetric-operators%2FNonclosure.lean%60.+Mecheri+%C2%A72+p.+80.+Run+the+pinned+Lean+checker+on+Nonclosure.lean.+Its+two+hypotheses+and+the+additional+distance+theorem+are+proved+in+SOLUTION.md.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20777-compact-perturbations-of-d-symmetric-operators-form.md)

### FORM-20714 · Solution: Realize every density for highly sparse sets

**Points if merged** · 500 (solution)

Answers Chu's revised Question 2.1. For every nonempty highly sparse B and every α in [0,1], some A+B has asymptotic density α.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20714-sparse-complements?expand=1&title=%5BFORM-20714%5D+Solution%3A+Realize+every+density+for+highly+sparse+sets&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20714%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20714%2Faghilliotti-sparse-complements.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36+with+pinned+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Chu%27s+revised+Question+2.1.+For+every+nonempty+highly+sparse+B+and+every+%CE%B1+in+%5B0%2C1%5D%2C+some+A%2BB+has+asymptotic+density+%CE%B1.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20714%2Fartifacts%2Faghilliotti-sparse-complements%2FHighlySparseComplements.lean%60.+HighlySparseComplements.lean+verifies+the+full+Question+2.1+theorem+with+pinned+Mathlib.+proof.md+explains+the+rotation+argument+and+credits+the+known+finite+case+and+Chu%27s+2022+correction.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20714-sparse-complements-form.md)

### FORM-20658 · Solution: Exact ranges for generalized finite operator pairs

**Points if merged** · 500 (solution)

[PR #2039](https://github.com/Okidoki9903/unsolved-science/pull/2039) is a merged specification audit proposing archival. It added the audit record. The stated derivation results are separate.

Answers Mecheri's §4 questions. The algebra α(f) is self-adjoint only for f=0. A scalar family gives the exact distance to the derivation range and the joint range of the adjoint-related pair. Explicit infinite-dimensional examples disprove Question 4.2 and both implications between Question 4.3(1) and (3).

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20658-derivation-ranges?expand=1&title=%5BFORM-20658%5D+Solution%3A+Exact+ranges+for+generalized+finite+operator+pairs&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20658%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20658%2Faghilliotti-derivation-ranges.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Mecheri%27s+%C2%A74+questions.+The+algebra+%CE%B1%28f%29+is+self-adjoint+only+for+f%3D0.+A+scalar+family+gives+the+exact+distance+to+the+derivation+range+and+the+joint+range+of+the+adjoint-related+pair.+Explicit+infinite-dimensional+examples+disprove+Question+4.2+and+both+implications+between+Question+4.3%281%29+and+%283%29.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20658%2Fartifacts%2Faghilliotti-derivation-ranges%2FRangePair.lean%60.+Lean+checks+exact+Hilbert+operator+distances+and+joint+ranges.+Written+proof+classifies+%CE%B1%28f%29%2C+explains+normality%2C+and+specifies+the+generated-pair+bracket+convention.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Copyable description](FORM-20658-derivation-ranges-form.md)

### FORM-20722 · Solution: Characterize integral sum graphs by rational rank

**Points if merged** · 500 (solution)

Answers Ye and Wang, p. 4 Problems 1 and 2. A graph admits distinct integral sum labels exactly when some edge-witness choice makes each collision and nonedge form increase the rational edge-row rank.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20722-integral-sum-rank?expand=1&title=%5BFORM-20722%5D+Solution%3A+Characterize+integral+sum+graphs+by+rational+rank&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20722%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20722%2Faghilliotti-integral-sum-rank.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0AAnswers+Ye+and+Wang%2C+p.+4+Problems+1+and+2.+A+graph+admits+distinct+integral+sum+labels+exactly+when+some+edge-witness+choice+makes+each+collision+and+nonedge+form+increase+the+rational+edge-row+rank.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20722%2Fartifacts%2Faghilliotti-integral-sum-rank%2FIntegralSum.lean%60.+The+2017+exclusive-label+method+is+credited.+The+separate+label-size+bound+is+written-only.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20722-integral-sum-rank-form.md)

### FORM-20308 · Solution: A non-Noetherian semi-graded Artin–Schelter regular algebra

**Points if merged** · 500 (solution)

Disproves Lezama's §4.3 Problem 4 over every field. An indecomposable connected semi-graded Artin–Schelter regular algebra of GK and left global dimension two has a nonzero augmentation quotient, zero divisors, and an infinite strict chain of left ideals.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20308-triangular-sas?expand=1&title=%5BFORM-20308%5D+Solution%3A+A+non-Noetherian+semi-graded+Artin%E2%80%93Schelter+regular+algebra&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20308%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20308%2Faghilliotti-triangular-sas.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ADisproves+Lezama%27s+%C2%A74.3+Problem+4+over+every+field.+An+indecomposable+connected+semi-graded+Artin%E2%80%93Schelter+regular+algebra+of+GK+and+left+global+dimension+two+has+a+nonzero+augmentation+quotient%2C+zero+divisors%2C+and+an+infinite+strict+chain+of+left+ideals.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20308%2Fartifacts%2Faghilliotti-triangular-sas%2FSASCandidates.lean%60.+Pinned+Lean+checks+the+exact+triangular+algebra%2C+ideal+chain%2C+idempotents+and+dual+Koszul+exactness.+The+manuscript+proves+semi-grading%2C+growth+and+global+dimension.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20308-triangular-sas-form.md)

### ARXC-30006 · Solution: Prove a uniform cutoff for Costas dot addition

**Points if merged** · 500 (solution)

[PR #659](https://github.com/Okidoki9903/unsolved-science/pull/659) is a collection and classification spec audit. This result answers Drakakis’s finite-cutoff question in Problem 11.

All five Costas dot-addition constructions in Drakakis's Section 3.2.2 fail over fields of size at least 2^100. This answers the finite-cutoff question in Problem 11, uniformly over primitive elements, phases, and insertion offsets.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30006-costas-dot-addition-cutoff?expand=1&title=%5BARXC-30006%5D+Solution%3A+Prove+a+uniform+cutoff+for+Costas+dot+addition&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30006%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30006%2Faghilliotti-costas-dot-addition-cutoff.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3%2C+Lean+4%0A%0A%23%23%23+Summary%0AAll+five+Costas+dot-addition+constructions+in+Drakakis%27s+Section+3.2.2+fail+over+fields+of+size+at+least+2%5E100.+This+answers+the+finite-cutoff+question+in+Problem+11%2C+uniformly+over+primitive+elements%2C+phases%2C+and+insertion+offsets.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Section+5.2+Problem+11+of+arXiv%3A1102.5727v1.+Read+SOLUTION.md+for+the+all-field+proof+using+Fu%E2%80%93Wan+Thms+4.5%E2%80%934.6.+Python+replays+6%2C728+finite+candidates.+Lean+checks+field+identities+and+intervals.+Merged+%23659+is+a+separate+spec+audit.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30006-costas-dot-addition-cutoff-form.md)

### FORM-20299 · Solution: Vanishing Berezin transforms can have nonvanishing weighted coefficients

**Points if merged** · 500 (solution)

Answers Problem 8 negatively at every positive Sobolev order. Smooth integrable symbols can have boundary-vanishing Berezin transforms while every same-order coefficient representation fails the required weighted boundary condition.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20299-vanishing-berezin-coefficients?expand=1&title=%5BFORM-20299%5D+Solution%3A+Vanishing+Berezin+transforms+can+have+nonvanishing+weighted+coefficients&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20299%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20299%2Faghilliotti-vanishing-berezin-coefficients.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AAnswers+Problem+8+negatively+at+every+positive+Sobolev+order.+Smooth+integrable+symbols+can+have+boundary-vanishing+Berezin+transforms+while+every+same-order+coefficient+representation+fails+the+required+weighted+boundary+condition.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20299%2Fartifacts%2Faghilliotti-vanishing-berezin-coefficients%2FThinBergman.lean%60.+%C2%A76+Problem+8%2C+p.+162.+Written+proof+covers+every+positive+order.+Lean+checks+the+explicit+first-order+kernel+and+coefficient+obstruction.+Credits+Looi+Prop.+6.1+for+operator+compactness%2C+whose+exact+coefficient+question+remains+separate.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20299-vanishing-berezin-coefficients-form.md)

### FORM-21157 · Solution: Geometric convergence for weak set contractions

**Points if merged** · 500 (solution)

[PR #1846](https://github.com/Okidoki9903/unsolved-science/pull/1846) audits single-valued Corollary 2.3. This result settles the bounded-set question in Problem 1.3.

Problem 1.3 has an affirmative answer for nonempty closed bounded values. Its control class is exactly θ(t)≥c·min(t,1) for some c>0, which supplies geometric orbit convergence.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21157-weak-set-contraction?expand=1&title=%5BFORM-21157%5D+Solution%3A+Geometric+convergence+for+weak+set+contractions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21157%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21157%2Faghilliotti-weak-set-contraction.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AProblem+1.3+has+an+affirmative+answer+for+nonempty+closed+bounded+values.+Its+control+class+is+exactly+%CE%B8%28t%29%E2%89%A5c%C2%B7min%28t%2C1%29+for+some+c%3E0%2C+which+supplies+geometric+orbit+convergence.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Named+source+question+addressed+in+the+stated+domain.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21157%2Fartifacts%2Faghilliotti-weak-set-contraction%2FBoundedHausdorff.lean%60.+Corollary+2.5+applies+after+the+new+control+minorant.+%231846+audits+Corollary+2.3.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21157-weak-set-contraction-form.md)

### FORM-20739 · Solution: Prove the partition power-product signs

**Points if merged** · 500 (solution)

[PR #1840](https://github.com/Okidoki9903/unsolved-science/pull/1840) audits Problem 7. This result proves all four partition coefficient signs of Problem 3.

Proves all four signs conjectured in Problem 3 for the partition power-product coefficients. For k≥1, n(8k)>0 while n(8k+2), n(8k+4), and n(8k+6) are all negative.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20739-partition-signs-lean?expand=1&title=%5BFORM-20739%5D+Solution%3A+Prove+the+partition+power-product+signs&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20739%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20739%2Faghilliotti-partition-signs-lean.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36+with+pinned+Mathlib%2C+Python+exact%0A%0A%23%23%23+Summary%0AProves+all+four+signs+conjectured+in+Problem+3+for+the+partition+power-product+coefficients.+For+k%E2%89%A51%2C+n%288k%29%3E0+while+n%288k%2B2%29%2C+n%288k%2B4%29%2C+and+n%288k%2B6%29+are+all+negative.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20739%2Fartifacts%2Faghilliotti-partition-signs-lean%2FPartitionSigns.lean%60.+Lean+uses+recurrence+%282%29%2C+derived+in+proof.md.+Run+%60python3+verify.py%60+in+the+artifact+directory+for+replay.+%231840+audits+Problem+7.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20739-partition-signs-lean-form.md)

### FORM-21883 · Solution: Counterexample to the printed critical-survival asymptotic

**Points if merged** · 500 (solution)

[PR #2014](https://github.com/Okidoki9903/unsolved-science/pull/2014) audits source scope and possible stronger hypotheses. This result disproves the printed Conjecture 1 under (4).

Lean proves that the survival asymptotic of printed Conjecture 1 fails under (4). A written argument gives a critical law whose survival beats every fixed inverse power along one subsequence.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21883-sparse-critical-survival?expand=1&title=%5BFORM-21883%5D+Solution%3A+Counterexample+to+the+printed+critical-survival+asymptotic&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21883%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21883%2Faghilliotti-sparse-critical-survival.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0ALean+proves+that+the+survival+asymptotic+of+printed+Conjecture+1+fails+under+%284%29.+A+written+argument+gives+a+critical+law+whose+survival+beats+every+fixed+inverse+power+along+one+subsequence.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21883%2Fartifacts%2Faghilliotti-sparse-critical-survival%2FSparse.lean%60.+Lean+proves+the+binary+counterexample+to+printed+%C2%A71+Conjecture+1+under+%284%29%2C+including+its+subcritical+input.+The+written+proof+gives+the+stronger+superpolynomial+subsequence.+Later+stronger-moment+versions+are+outside+scope.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21883-sparse-critical-survival-form.md)

### ARXC-30163 · Solution: Prove Conjecture 6.3 with three voter classes

**Points if merged** · 500 (solution)

[PR #520](https://github.com/Okidoki9903/unsolved-science/pull/520) is a bounded-weight enumeration dead end. This result proves Conjecture 6.3 with three voter classes.

Proves Conjecture 6.3 with exactly three voter classes. For every r ≥ 5 and m ≥ 3 the constructed game has r shift-minimal winning types and shortest invariant trade of length m+1.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30163-invariant-trades-three-classes?expand=1&title=%5BARXC-30163%5D+Solution%3A+Prove+Conjecture+6.3+with+three+voter+classes&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30163%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30163%2Faghilliotti-invariant-trades-three-classes.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AProves+Conjecture+6.3+with+exactly+three+voter+classes.+For+every+r+%E2%89%A5+5+and+m+%E2%89%A5+3+the+constructed+game+has+r+shift-minimal+winning+types+and+shortest+invariant+trade+of+length+m%2B1.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FARXC-30163%2Fartifacts%2Faghilliotti-invariant-trades-three-classes%2FTradeThree.lean%60.+Lemma+6.1+is+the+two-row+case.+This+proves+invariant+trades+only.+%23520+covers+bounded-weight+enumeration.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30163-invariant-trades-three-classes-form.md)

### FORM-20728 · Solution: Characterize ring embeddings of skew lattices

**Points if merged** · 500 (solution)

Universal integer-span criterion for ring idempotent embeddings under both source joins, including primitive lattices and arbitrarily long skew chains.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20728-skew-lattice-ring-embedding?expand=1&title=%5BFORM-20728%5D+Solution%3A+Characterize+ring+embeddings+of+skew+lattices&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20728%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20728%2Faghilliotti-skew-lattice-ring-embedding.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4%2C+Python+3%2C+SymPy+1.14%0A%0A%23%23%23+Summary%0ALean+proves+the+integer-span+criterion+for+both+ring+joins+in+Problems+1.2%E2%80%931.3%2C+including+primitive+lattices+and+all+skew+chains.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Printed+p.+2.+The+manuscript+proves+the+finite-ring+bound+and+intrinsic+primitive+criterion%2C+citing+Leech+Ex.+2.4.1+and+Cvetko-Vah+Lemma+3.+SymPy+1.14+checks+six+cases+and+accepts+any+finite+table.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20728-skew-lattice-ring-embedding-form.md)

### FORM-21886 · Solution: Tikhonov regularization can have unbounded multiplicity

**Points if merged** · 500 (solution)

One compact scalar pseudomonotone VI has a unique solution, but at least two Tikhonov-regularized solutions for every 0<ε<1/1296 and at least J for every 0<ε<(10J+10)^−4.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21886-tikhonov-nonuniqueness?expand=1&title=%5BFORM-21886%5D+Solution%3A+Tikhonov+regularization+can+have+unbounded+multiplicity&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21886%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21886%2Faghilliotti-tikhonov-nonuniqueness.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AOne+compact+scalar+pseudomonotone+VI+has+a+unique+solution%2C+but+at+least+two+Tikhonov-regularized+solutions+for+every+0%3C%CE%B5%3C1%2F1296+and+at+least+J+for+every+0%3C%CE%B5%3C%2810J%2B10%29%5E%E2%88%924.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21886%2Fartifacts%2Faghilliotti-tikhonov-nonuniqueness%2FTikhonov.lean%60.+Answers+Hao+%C2%A73+%2F+Khanh+%C2%A72+uniqueness.+Tam%E2%80%93Yao%E2%80%93Yen+resolved+pseudomonotonicity.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21886-tikhonov-nonuniqueness-form.md)

### FORM-20646 · Solution: Nonseparability of fuzzy Gromov–Hausdorff spaces

**Points if merged** · 500 (solution)

[PR #1840](https://github.com/Okidoki9903/unsolved-science/pull/1840) is a Q2 spec audit. This result answers Q1 for the minimum t-norm and proves the attributed finite-net consequence in Q2.

Q1 fails for the minimum t-norm even with arbitrary ambient fuzzy metric spaces. Q2 is the attributed Gregori–Romaguera finite-net corollary.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20646-fuzzy-gh-density-and-nonseparability?expand=1&title=%5BFORM-20646%5D+Solution%3A+Nonseparability+of+fuzzy+Gromov%E2%80%93Hausdorff+spaces&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20646%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20646%2Faghilliotti-fuzzy-gh-density-and-nonseparability.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AFor+the+minimum+t-norm%2C+Q1+has+a+negative+answer%3A+no+countable+family+approximates+all+compact+fuzzy+metric+spaces%2C+even+with+arbitrary+ambient+fuzzy+metric+spaces.+Q2+follows+from+the+attributed+finite-net+theorem.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20646%2Fartifacts%2Faghilliotti-fuzzy-gh-density-and-nonseparability%2FFuzzyGH.lean%60.+Lean+checks+both+statements.+Q2+uses+published+Gregori%E2%80%93Romaguera+finite+nets.+%231840+is+a+Q2+spec+audit.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20646-fuzzy-gh-density-and-nonseparability-form.md)

### FORM-20394 · Solution: Disprove the Dynamical Norm Conjecture

**Points if merged** · 500 (solution)

[PR #1803](https://github.com/Okidoki9903/unsolved-science/pull/1803) audits Problem 9. This result gives a counterexample to the distinct Dynamical Norm Conjecture in Problem 13.

Disproves Akiyama's Dynamical Norm Conjecture, Problem 13. A non-simple Parry number with minimal preperiod 3 and period 15 has absolute algebraic norm 236 and the conjectured digit difference 472.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20394-dynamical-norm?expand=1&title=%5BFORM-20394%5D+Solution%3A+Disprove+the+Dynamical+Norm+Conjecture&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20394%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20394%2Faghilliotti-dynamical-norm.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%0A%0A%23%23%23+Summary%0ADisproves+Akiyama%27s+Dynamical+Norm+Conjecture%2C+Problem+13.+A+non-simple+Parry+number+with+minimal+preperiod+3+and+period+15+has+absolute+algebraic+norm+236+and+the+conjectured+digit+difference+472.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+in+the+artifact+directory.+%5BProblem+13%2C+printed+p.+8%5D%28https%3A%2F%2Fwww.numdam.org%2Fitem%2F10.5802%2Facirm.2.pdf%23page%3D7%29.+%231803+audits+Problem+9.+Integer%2C+rational+and+finite-field+checks+verify+the+witness.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20394-dynamical-norm-form.md)

### FORM-21908 · Solution: The Cauchy limit for Nörlund polynomial zeros

**Points if merged** · 500 (solution)

[PR #792](https://github.com/Okidoki9903/unsolved-science/pull/792) audits the separate §12.1 zero-locus conjecture. This result answers the §12.2 limiting Cauchy law.

Proves Oury’s §12.2 Cauchy zero law for every fixed positive integer order of the Nörlund polynomials. The CDF converges at every real cutoff, with uniform error O(p^(-1/2)) proved in writing.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21908-norlund-cauchy-zero-law?expand=1&title=%5BFORM-21908%5D+Solution%3A+The+Cauchy+limit+for+N%C3%B6rlund+polynomial+zeros&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21908%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21908%2Faghilliotti-norlund-cauchy-zero-law.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AProves+Oury%E2%80%99s+%C2%A712.2+Cauchy+zero+law+for+every+fixed+positive+integer+order+of+the+N%C3%B6rlund+polynomials.+The+CDF+converges+at+every+real+cutoff%2C+with+uniform+error+O%28p%5E%28-1%2F2%29%29+proved+in+writing.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21908%2Fartifacts%2Faghilliotti-norlund-cauchy-zero-law%2FRootGrid.lean%60.+Oury+%C2%A712.2+p43.+Lean+checks+exact+Cauchy+CDF+limit+for+the+source+finite-difference+roots%2C+conditional+on+published+KTV+Prop.+2.5+degree%2C+line+and+simplicity+facts+mapped+in+manuscript.+L%C3%B3pez%E2%80%93Temme+credited.+%23792+treats+%C2%A712.1+instead.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21908-norlund-cauchy-zero-law-form.md)

### FORM-20050 · Solution: Improve binary regular expression omission bound

**Points if merged** · 500 (solution)

[PR #1060](https://github.com/Okidoki9903/unsolved-science/pull/1060) is a spec audit of the separate B1 conversion question. This result improves the lower exponent in Open Problem 6.

Improves the explicit lower exponent for Open Problem 6 from 1/75 to 1/12. A binary regular expression of width 12k+64 first omits a word of length (3k+4)2^(k-1)+2.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20050-binary-regexp-shortest-omission?expand=1&title=%5BFORM-20050%5D+Solution%3A+Improve+binary+regular+expression+omission+bound&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20050%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20050%2Faghilliotti-binary-regexp-shortest-omission.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3%0A%0A%23%23%23+Summary%0AImproves+the+explicit+lower+exponent+for+Open+Problem+6+from+1%2F75+to+1%2F12.+A+binary+regular+expression+of+width+12k%2B64+first+omits+a+word+of+length+%283k%2B4%292%5E%28k-1%29%2B2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Open+Problem+6+asks+for+improved+bounds.+New+lower+proof+handles+all+k%2C+with+exact+Thompson+BFS+checks+for+k%3D1%E2%80%938.+Martynova%E2%80%93Okhotin+supply+the+existing+upper+bound.+%231060+is+a+separate+open+conversion+spec+audit.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20050-binary-regexp-shortest-omission-form.md)

### FORM-20304 · Solution: A gap in both Hölder extension spectra

**Points if merged** · 500 (solution)

Disproves both metric-space interval assertions in Problem 5.5. The separate Banach-space question remains open.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20304-holder-spectrum?expand=1&title=%5BFORM-20304%5D+Solution%3A+A+gap+in+both+H%C3%B6lder+extension+spectra&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20304%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20304%2Faghilliotti-holder-spectrum.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ADisproves+both+interval+assertions+in+Problem+5.5+for+metric+spaces.+At+C%3D101%2F100%2C+the+four-point+subset+%7B0%2C1%2C2%2C4%7D+of+the+line+and+a+circle+yield+two+extension+spectra+that+contain+one+small+exponent+and+1+but+omit+1%2F2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20304%2Fartifacts%2Faghilliotti-holder-spectrum%2FHolderSpectrum.lean%60.+Lean+quantifies+over+all+partial+maps+at+the+included+exponents.+The+separate+Banach-space+case+remains+open.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20304-holder-spectrum-form.md)

### FORM-20978 · Solution: Square integrability of the Euclidean fractional walk kernel

**Points if merged** · 500 (solution)

Solves Surgailis’s Problem 1. The regular Euclidean fractional walk kernel is square-integrable exactly when its weighted characteristic-function energy is finite. The zero-step atom is singular.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20978-spatial-fractional-kernel?expand=1&title=%5BFORM-20978%5D+Solution%3A+Square+integrability+of+the+Euclidean+fractional+walk+kernel&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20978%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20978%2Faghilliotti-spatial-fractional-kernel.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ASolves+Surgailis%E2%80%99s+Problem+1.+The+regular+Euclidean+fractional+walk+kernel+is+square-integrable+exactly+when+its+weighted+characteristic-function+energy+is+finite.+The+zero-step+atom+is+singular.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20978%2Fartifacts%2Faghilliotti-spatial-fractional-kernel%2FEuclideanAbel.lean%60.+Surgailis+%C2%A72+Problem+1.+Lean+checks+the+Abel+series%2C+L%C2%B2+criterion+and+singular+atom.+Credits+lattice+prior+work.+Written+proof+adds+sharp+drift+thresholds.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20978-spatial-fractional-kernel-form.md)

### ARXC-30104 · Solution: Classify geodetic Petersen subdivisions

**Points if merged** · 500 (solution)

[PR #1333](https://github.com/Okidoki9903/unsolved-science/pull/1333) audits the exact counting conventions. This result proves the §3.B.1 labelled formula and the Petersen case of §3.A.

Classifies all geodetic Petersen subdivisions by six nonnegative matching weights. At every diameter d ≥ 2 there are binomial(d+3,5) fixed-core assignments, resolving Frasser §3.B.1 and the Petersen case of §3.A.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30104-geodetic-petersen-all-diameters?expand=1&title=%5BARXC-30104%5D+Solution%3A+Classify+geodetic+Petersen+subdivisions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30104%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30104%2Faghilliotti-geodetic-petersen-all-diameters.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+3%0A%0A%23%23%23+Summary%0AClassifies+all+geodetic+Petersen+subdivisions+by+six+nonnegative+matching+weights.+At+every+diameter+d+%E2%89%A5+2+there+are+binomial%28d%2B3%2C5%29+fixed-core+assignments%2C+resolving+Frasser+%C2%A73.B.1+and+the+Petersen+case+of+%C2%A73.A.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Open+audit+%231333+clarifies+the+fixed-core+count.+Two+exact+tree+checks+exclude+all+18+noncanonical+profiles.+The+manuscript+proves+the+reduction+and+all+diameters%2C+with+12+unlabeled+types+at+d%3D8.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30104-geodetic-petersen-all-diameters-form.md)

### FORM-20539 · Solution: Sharp conditions for the power integral inequality

**Points if merged** · 500 (solution)

For α,β>0, Nchama's Open Problem 1 holds for all f≥x−a iff λ≤p and I^λ≤I. For unrestricted positive f it holds iff λ=p and I≤1. Here p=(α+β)/β and I=(b-a)^(α+β+1)/(α+β+1).

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20539-sharp-power-integral-conditions?expand=1&title=%5BFORM-20539%5D+Solution%3A+Sharp+conditions+for+the+power+integral+inequality&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20539%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20539%2Faghilliotti-sharp-power-integral-conditions.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AFor+%CE%B1%2C%CE%B2%3E0%2C+Nchama%27s+Open+Problem+1+holds+for+all+f%E2%89%A5x%E2%88%92a+iff+%CE%BB%E2%89%A4p+and+I%5E%CE%BB%E2%89%A4I.+For+unrestricted+positive+f+it+holds+iff+%CE%BB%3Dp+and+I%E2%89%A41.+Here+p%3D%28%CE%B1%2B%CE%B2%29%2F%CE%B2+and+I%3D%28b-a%29%5E%28%CE%B1%2B%CE%B2%2B1%29%2F%28%CE%B1%2B%CE%B2%2B1%29.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Named+source+question+addressed+in+the+stated+domain.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20539%2Fartifacts%2Faghilliotti-sharp-power-integral-conditions%2FSharpIntegral.lean%60.+Credits+Chai-Zhao-Du.+Refutes+Kashuri-Liko+%282016%29+with+12%3C16.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20539-sharp-power-integral-conditions-form.md)

### FORM-20215 · Solution: Disprove both noncommutative LFED assertions

**Points if merged** · 500 (solution)

[PR #1803](https://github.com/Okidoki9903/unsolved-science/pull/1803) specifies Conjecture 1.5 for ordinary and E-derivations. This result disproves both clauses.

Disproves both clauses of the characteristic-zero LFED conjecture. On 2-by-2 rational Laurent matrices, the Euler derivation and identity minus dilation share a constant-term kernel that fails the Mathieu property.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20215-laurent-lfed?expand=1&title=%5BFORM-20215%5D+Solution%3A+Disprove+both+noncommutative+LFED+assertions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20215%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20215%2Faghilliotti-laurent-lfed.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ADisproves+both+clauses+of+the+characteristic-zero+LFED+conjecture.+On+2-by-2+rational+Laurent+matrices%2C+the+Euler+derivation+and+identity+minus+dilation+share+a+constant-term+kernel+that+fails+the+Mathieu+property.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20215%2Fartifacts%2Faghilliotti-laurent-lfed%2FLaurentImage.lean%60.+Lean+verifies+both+map-class+disproofs.+The+fixture+adapts+Liu%27s+Theorem+3.1+from+the+scalar+trace+to+the+matrix-valued+kernel.+%231803+audits+Conjecture+1.5.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20215-laurent-lfed-form.md)

### FORM-20986 · Solution: The sixth-power zeta-tail floor for every index

**Points if merged** · 500 (solution)

Proves Xu–Zhang–Chen’s sixth-power reciprocal zeta-tail floor formula for every positive index. The uncorrected polynomial first stabilizes at 782.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20986-sixth-power-zeta-tail?expand=1&title=%5BFORM-20986%5D+Solution%3A+The+sixth-power+zeta-tail+floor+for+every+index&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20986%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20986%2Faghilliotti-sixth-power-zeta-tail.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AProves+Xu%E2%80%93Zhang%E2%80%93Chen%E2%80%99s+sixth-power+reciprocal+zeta-tail+floor+formula+for+every+positive+index.+The+uncorrected+polynomial+first+stabilizes+at+782.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20986%2Fartifacts%2Faghilliotti-sixth-power-zeta-tail%2FZetaSix.lean%60.+Remark+4.2+eq.+%284.19%29%2C+all+positive+n+at+s%3D6.+Lean+checks+the+literal+real+series%2C+rational+enclosure%2C+812+finite+cases+and+sharp+threshold+782.+Hwang%E2%80%93Song+and+Knyszewski+receive+credit+for+the+earlier+eventual+formulas.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20986-sixth-power-zeta-tail-form.md)

### FORM-20090 · Solution: Two extensions of a six-arc with fixed Segre exponent

**Points if merged** · 500 (solution)

Two distinct 33-arcs of the same fixed exponent-four projective type share a six-arc in PG(3,32), refuting fixed-exponent uniqueness in Hirschfeld–Thas §4.10(e).

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20090-two-segre-arc-extensions?expand=1&title=%5BFORM-20090%5D+Solution%3A+Two+extensions+of+a+six-arc+with+fixed+Segre+exponent&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20090%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20090%2Faghilliotti-two-segre-arc-extensions.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Python+exact%0A%0A%23%23%23+Summary%0ATwo+distinct+33-arcs+of+the+same+fixed+exponent-four+projective+type+share+a+six-arc+in+PG%283%2C32%29%2C+refuting+fixed-exponent+uniqueness+in+Hirschfeld%E2%80%93Thas+%C2%A74.10%28e%29.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+to+check+every+finite+predicate.+Both+extensions+use+fixed+exponent+four.+Classical+inequivalence+with+the+twisted+cubic+and+the+unique+twisted+cubic+through+six+points+already+refute+unrestricted+uniqueness+across+different+exponents.+This+witness+establishes+the+stronger+fixed-exponent+failure.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20090-two-segre-arc-extensions-form.md)

### FORM-20985 · Solution: An infinite envelope fiber for a Bochner tube at infinity

**Points if merged** · 500 (solution)

[PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860) specifies the two open traits in Question 2.3. This result gives an infinite-fiber counterexample to both.

Answers both parts of Hazra's Open Question 2.3 negatively. A Bochner tube at infinity in C³ with a round-ball tube type has an infinite envelope fiber.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20985-bochner-tube-infinity?expand=1&title=%5BFORM-20985%5D+Solution%3A+An+infinite+envelope+fiber+for+a+Bochner+tube+at+infinity&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20985%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20985%2Faghilliotti-bochner-tube-infinity.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+both+parts+of+Hazra%27s+Open+Question+2.3+negatively.+A+Bochner+tube+at+infinity+in+C%C2%B3+with+a+round-ball+tube+type+has+an+infinite+envelope+fiber.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20985%2Fartifacts%2Faghilliotti-bochner-tube-infinity%2FTubeGeometry.lean%60.+Written+proof+with+auxiliary+Lean+geometry%2Flogarithm+patch+and+fiber-injection+checks.+Uses+Hazra%E2%80%93Porten+Lemma+2.3+for+the+bounded+seed+and+Nemirovskii%E2%80%93Shafikov+Lemma+2.1+for+map+extension.+Source+permits+n%E2%89%A52+and+the+witness+is+in+C%C2%B3.+%231860+is+an+open+spec+audit+of+Q2.3.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20985-bochner-tube-infinity-form.md)

### FORM-20133 · Solution: Disprove the fuzzy partition integer-ratio conjecture

**Points if merged** · 500 (solution)

Disproves Problem 7.1. A continuous normal generating kernel satisfies integral symmetry (5) and gives a generalized uniform fuzzy partition with nonintegral bandwidth-to-shift ratio 3/2.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20133-fuzzy-partition?expand=1&title=%5BFORM-20133%5D+Solution%3A+Disprove+the+fuzzy+partition+integer-ratio+conjecture&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20133%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20133%2Faghilliotti-noninteger-fuzzy-partition.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ADisproves+Problem+7.1.+A+continuous+normal+generating+kernel+satisfies+integral+symmetry+%285%29+and+gives+a+generalized+uniform+fuzzy+partition+with+nonintegral+bandwidth-to-shift+ratio+3%2F2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20133%2Fartifacts%2Faghilliotti-noninteger-fuzzy-partition%2FCounterexample.lean%60.+Lean+verifies+the+full+h%2Fr%3D3%2F2+counterexample.+The+manuscript+restores+the+integer-ratio+iff+under+interior+differentiability+and+a+nonzero+right+derivative+at+zero.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20133-noninteger-fuzzy-partition-form.md)

### FORM-20705 · Solution: Principal-block test for the separating dual cones

**Points if merged** · 500 (solution)

[PR #1840](https://github.com/Okidoki9903/unsolved-science/pull/1840) audits the separate primal membership test in Problem 1. This result answers Problems 2 and 3 on the dual and moments.

An exact principal-block description of the separating dual cones and their homogeneous moment interpretation.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20705-toric-dual-block-test?expand=1&title=%5BFORM-20705%5D+Solution%3A+Principal-block+test+for+the+separating+dual+cones&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20705%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20705%2Faghilliotti-toric-dual-block-test.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAn+exact+principal-block+description+of+the+separating+dual+cones+and+their+homogeneous+moment+interpretation.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20705%2Fartifacts%2Faghilliotti-toric-dual-block-test%2FCylinder.lean%60.+Source+%C2%A73.2+Open+Problems+2%E2%80%933.+Lean+checks+the+full+PSD+plus+toric-core+atom+equivalence+for+finite+cylinders.+The+manuscript+derives+the+dual+test+and+sharp+atom+count.+Exact+Python+replays+the+ternary+sextic+example.+%231840+audits+distinct+Problem+1.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20705-toric-dual-block-test-form.md)

### FORM-20199 · Solution: Characterize testing sets for the directional index

**Points if merged** · 500 (solution)

[PR #1803](https://github.com/Okidoki9903/unsolved-science/pull/1803) audits the separate Problem 6. This result gives the sharp testing-set criterion in Problem 12.

Solves Bandura and Skaskiv’s Problem 12. A set determines every entire function’s directional L-index for every positive continuous weight exactly when its union of direction lines is dense.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20199-directional-index-testing-sets?expand=1&title=%5BFORM-20199%5D+Solution%3A+Characterize+testing+sets+for+the+directional+index&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20199%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20199%2Faghilliotti-directional-index-testing-sets.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ABandura-Skaskiv+Problem+12.+Universal+exact+sampling+of+the+directional+L-index+holds+exactly+when+the+tested+direction+lines+have+dense+union.+A+missed+open+set+allows+a+positive+continuous+weight+with+sampled+index+zero+and+global+index+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20199%2Fartifacts%2Faghilliotti-directional-index-testing-sets%2FDirectionalIndex.lean%60.+Lean+checks+the+slice+derivatives+and+sharp+0-versus-1+gap.+Credits+2008+sufficiency.+%231803+audits+Problem+6.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20199-directional-index-testing-sets-form.md)

### FORM-21959 · Solution: Sharp fractional-integral ratio conditions

**Points if merged** · 500 (solution)

For α>0 and μ>−1, Dahmani–Metakkel El Ard (28) holds for every positive continuous f and every t>0 iff d=0 or both μ=0 and dδ≥0, where d=β−γ. An exact example refutes the 2012 proposed answer.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21959-fractional-integral-ratio-conditions?expand=1&title=%5BFORM-21959%5D+Solution%3A+Sharp+fractional-integral+ratio+conditions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21959%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21959%2Faghilliotti-fractional-integral-ratio-sharp.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AFor+%CE%B1%3E0+and+%CE%BC%3E%E2%88%921%2C+Dahmani%E2%80%93Metakkel+El+Ard+%2828%29+holds+for+every+positive+continuous+f+and+every+t%3E0+iff+d%3D0+or+both+%CE%BC%3D0+and+d%CE%B4%E2%89%A50%2C+where+d%3D%CE%B2%E2%88%92%CE%B3.+An+exact+example+refutes+the+2012+proposed+answer.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21959%2Fartifacts%2Faghilliotti-fractional-integral-ratio-sharp%2FFractional.lean%60.+Source+%C2%A74+p.45.+Lean+checks+continuous+ramp+necessity+and+the+exact+2012+counterexample.+The+manuscript+identifies+the+kernel+and+proves+sufficiency.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21959-fractional-integral-ratio-sharp-form.md)

### FORM-20702 · Solution: Characterize hole-cyclically orientable graphs by incidence bipartiteness

**Points if merged** · 500 (solution)

[PR #1857](https://github.com/Okidoki9903/unsolved-science/pull/1857) audits the separate printed p. 13 edge-color multiplicity question. This result answers the p. 9 orientation-free characterization.

Answers Beisegel's GROW 2024 p. 9 Problem 1. A graph is hole-cyclically orientable exactly when its undirected incidence graph joined at chordless-cycle corners is bipartite.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20702-hole-cyclic-incidence-characterization?expand=1&title=%5BFORM-20702%5D+Solution%3A+Characterize+hole-cyclically+orientable+graphs+by+incidence+bipartiteness&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20702%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20702%2Faghilliotti-hole-cyclic-incidence-characterization.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0AAnswers+Beisegel%27s+GROW+2024+p.+9+Problem+1.+A+graph+is+hole-cyclically+orientable+exactly+when+its+undirected+incidence+graph+joined+at+chordless-cycle+corners+is+bipartite.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20702%2Fartifacts%2Faghilliotti-hole-cyclic-incidence-characterization%2FIncidence.lean%60+from+the+repo+root.+The+manuscript+gives+polynomial+recognition.+Linear+recognition+stays+open.+Prior+%231857+audits+p.+13+edge-color+multiplicities.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20702-hole-cyclic-incidence-characterization-form.md)

### FORM-20092 · Solution: Disprove weak Picard remetrization on a compact square

**Points if merged** · 500 (solution)

Disproves Open question 2D. A continuous map of the compact square has its fixed set as the intersection of its iterated images, yet no topologically equivalent scalar metric makes its successive orbit steps contract geometrically.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20092-compact-remetrization?expand=1&title=%5BFORM-20092%5D+Solution%3A+Disprove+weak+Picard+remetrization+on+a+compact+square&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20092%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20092%2Faghilliotti-compact-weak-picard-counterexample.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ADisproves+Open+question+2D.+A+continuous+map+of+the+compact+square+has+its+fixed+set+as+the+intersection+of+its+iterated+images%2C+yet+no+topologically+equivalent+scalar+metric+makes+its+successive+orbit+steps+contract+geometrically.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile%60+on+the+bundled+ReMetric.lean.+%60WeakPicard2D.counterexample%60+proves+the+full+negative+answer+to+Open+question+2D+%28p.+19%29%2C+keeping+the+specified+cone+K.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20092-compact-weak-picard-counterexample-form.md)

### FORM-20522 · Solution: Weakly convergent increasing nets force cone normality

**Points if merged** · 500 (solution)

[PR #1809](https://github.com/Okidoki9903/unsolved-science/pull/1809) audits the separate Problem 2.5. This result answers Open Problem 6.2 on normal cones and weakly convergent increasing nets.

Answers Glück's Open Problem 6.2. Lean constructs a norm-one increasing net converging weakly to zero in every ordered Banach space with a nonnormal cone.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20522-normality-from-weak-nets?expand=1&title=%5BFORM-20522%5D+Solution%3A+Weakly+convergent+increasing+nets+force+cone+normality&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20522%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20522%2Faghilliotti-normality-from-weak-nets.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Gl%C3%BCck%27s+Open+Problem+6.2.+Lean+constructs+a+norm-one+increasing+net+converging+weakly+to+zero+in+every+ordered+Banach+space+with+a+nonnormal+cone.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20522%2Fartifacts%2Faghilliotti-normality-from-weak-nets%2FWeakNets.lean%60.+The+final+theorem+uses+Mathlib%27s+weak+topology+and+includes+the+norm-bounded+variant.+Upstream+%231809+audits+the+distinct+Problem+2.5.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20522-normality-from-weak-nets-form.md)

### FORM-20740 · Solution: Determine the directed geodesic diameter of Hamming graphs

**Points if merged** · 500 (solution)

Solves Protasov's Problem 7. In the Cartesian product of m complete graphs of order n, every orientation admits a directed geodesic of length min(m,n−1), and an explicit modular-color orientation admits no longer one.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20740-hamming-directed-diameter?expand=1&title=%5BFORM-20740%5D+Solution%3A+Determine+the+directed+geodesic+diameter+of+Hamming+graphs&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20740%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20740%2Faghilliotti-hamming-directed-diameter.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ASolves+Protasov%27s+Problem+7.+In+the+Cartesian+product+of+m+complete+graphs+of+order+n%2C+every+orientation+admits+a+directed+geodesic+of+length+min%28m%2Cn%E2%88%921%29%2C+and+an+explicit+modular-color+orientation+admits+no+longer+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20740%2Fartifacts%2Faghilliotti-hamming-directed-diameter%2FHammingDiameter.lean%60.+Lean+checks+the+exact+shortest-path+lower+bound+and+sharp+orientation.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20740-hamming-directed-diameter-form.md)

### FORM-21901 · Solution: Empty tangent-bundle resolvent in a compact CAT(0) space

**Points if merged** · 500 (solution)

[PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860) distinguishes the known A/B counterexamples and special Approach C settings and poses the remaining C question. This result disproves surjectivity for Approach C.

Answers Question 1, Approach C, negatively. In a compact CAT(0) space made by gluing Euclidean pages, three monotone tangent vectors force an empty resolvent at the origin in every maximal extension.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21901-cat0-tangent-minty-counterexample?expand=1&title=%5BFORM-21901%5D+Solution%3A+Empty+tangent-bundle+resolvent+in+a+compact+CAT%280%29+space&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21901%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21901%2Faghilliotti-cat0-tangent-minty-counterexample.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AAnswers+Question+1%2C+Approach+C%2C+negatively.+In+a+compact+CAT%280%29+space+made+by+gluing+Euclidean+pages%2C+three+monotone+tangent+vectors+force+an+empty+resolvent+at+the+origin+in+every+maximal+extension.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21901%2Fartifacts%2Faghilliotti-cat0-tangent-minty-counterexample%2FCoordinates.lean%60.+Written+geometry+with+exact+Lean+coordinate+certificate.+Question+1%2C+Approach+C.+Related+%231860+is+a+source+audit.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21901-cat0-tangent-minty-counterexample-form.md)

### FORM-21076 · Solution: Refute reconstruction from coprime power subgroups

**Points if merged** · 500 (solution)

Disproves Shtawzen’s Conjecture 1. Two nonisomorphic groups of order 294 have isomorphic actual square subgroups and isomorphic actual cube subgroups.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21076-monic-group-power-subgroups?expand=1&title=%5BFORM-21076%5D+Solution%3A+Refute+reconstruction+from+coprime+power+subgroups&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21076%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21076%2Faghilliotti-monic-group-power-subgroups.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0ADisproves+Shtawzen%E2%80%99s+Conjecture+1.+Two+nonisomorphic+groups+of+order+294+have+isomorphic+actual+square+subgroups+and+isomorphic+actual+cube+subgroups.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+in+the+artifact+directory.+Lean+checks+actual+power+images+and+both+isomorphisms%2C+and+disproves+ambient+isomorphism.+Conjecture+1+only.+Gardam+is+credited+in+the+proof.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21076-monic-group-power-subgroups-form.md)

### FORM-21202 · Solution: Classify finite groups satisfying the subgroup-exponent bound

**Points if merged** · 500 (solution)

Solves Tărnăuceanu’s Problems 1 and 2. The finite groups meeting the subgroup-exponent bound are exactly the cyclic groups of deficient or perfect order, and this class is closed under subgroups and quotients.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21202-subgroup-exponent-classification?expand=1&title=%5BFORM-21202%5D+Solution%3A+Classify+finite+groups+satisfying+the+subgroup-exponent+bound&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21202%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21202%2Faghilliotti-subgroup-exponent-classification.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ASolves+T%C4%83rn%C4%83uceanu%E2%80%99s+Problems+1+and+2.+The+finite+groups+meeting+the+subgroup-exponent+bound+are+exactly+the+cyclic+groups+of+deficient+or+perfect+order%2C+and+this+class+is+closed+under+subgroups+and+quotients.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21202%2Fartifacts%2Faghilliotti-subgroup-exponent-classification%2FExponentCount.lean%60.+Lean+proves+the+classification+and+closure+under+subgroups+and+quotients.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21202-subgroup-exponent-classification-form.md)

### FORM-21935 · Solution: Sharp residual stability for double-averaged orbital maps

**Points if merged** · 500 (solution)

Solves Filomat §4 for positive second weights. Sharp original-equation residual bounds hold for both strongly decreasing quadratic and weighted weak convex orbital maps. Uniqueness gives well-posedness.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21935-positive-weight-orbital-stability?expand=1&title=%5BFORM-21935%5D+Solution%3A+Sharp+residual+stability+for+double-averaged+orbital+maps&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21935%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21935%2Faghilliotti-positive-weight-orbital-stability.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ASolves+Filomat+%C2%A74+for+positive+second+weights.+Sharp+original-equation+residual+bounds+hold+for+both+strongly+decreasing+quadratic+and+weighted+weak+convex+orbital+maps.+Uniqueness+gives+well-posedness.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21935%2Fartifacts%2Faghilliotti-positive-weight-orbital-stability%2FOrbitalStability.lean%60.+Lean+checks+both+sharp+bounds+and+well-posedness.+Published+averaged-equation+results+are+credited+in+the+proof.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21935-positive-weight-orbital-stability-form.md)

### FORM-20586 · Solution: Gaussian zeros violate the upper-density bound

**Points if merged** · 500 (solution)

[PR #1809](https://github.com/Okidoki9903/unsolved-science/pull/1809) audits Problem 2.4 and lists Problem 4.12 as a distinct open question. This result disproves the inequality in Problem 4.12.

Lean disproves Gröchenig's Problem 4.12. An explicit bounded Gaussian shift series has upper zero density at least 2 and upper coefficient sign-change density at most 3/2.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20586-separated-gaussian-zero-density?expand=1&title=%5BFORM-20586%5D+Solution%3A+Gaussian+zeros+violate+the+upper-density+bound&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20586%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20586%2Faghilliotti-separated-gaussian-zero-density.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ALean+disproves+Gr%C3%B6chenig%27s+Problem+4.12.+An+explicit+bounded+Gaussian+shift+series+has+upper+zero+density+at+least+2+and+upper+coefficient+sign-change+density+at+most+3%2F2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20586%2Fartifacts%2Faghilliotti-separated-gaussian-zero-density%2FGaussianDensity.lean%60.+Lean+checks+the+recorded+density+reversal.+The+sharper+densities+are+written.+PR+%231809+audits+P2.4.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20586-separated-gaussian-zero-density-form.md)

### FORM-20794 · Solution: Dreidel first-ruin moment ratio counterexample

**Points if merged** · 500 (solution)

Refutes Banderier's Dreidel Conjecture 3. Under the printed first-ruin rules, two players starting with three tokens give E[T]^2/Var(T) = 1374778084/1023145823, distinct from 2/3.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20794-dreidel-first-ruin-ratio-exact?expand=1&title=%5BFORM-20794%5D+Solution%3A+Dreidel+first-ruin+moment+ratio+counterexample&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20794%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20794%2Faghilliotti-dreidel-first-ruin-ratio.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0ARefutes+Banderier%27s+Dreidel+Conjecture+3.+Under+the+printed+first-ruin+rules%2C+two+players+starting+with+three+tokens+give+E%5BT%5D%5E2%2FVar%28T%29+%3D+1374778084%2F1023145823%2C+distinct+from+2%2F3.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+check.py+from+the+artifact+directory+to+replay+both+exact+finite+moment+systems.+Item+6%2C+V2%2C+Conjecture+3.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20794-dreidel-first-ruin-ratio-form.md)

### FORM-20701 · Solution: Super edge-magic labels for Swita’s even-square cycle books

**Points if merged** · 500 (solution)

[PR #957](https://github.com/Okidoki9903/unsolved-science/pull/957) treats Problem 2 on odd-square obstructions. This result answers Problem 1 on even-square labels.

Solves Swita et al.'s Problem 1. Every mixed cycle book with 2r square pages and b triangular pages has a super edge-magic total labeling when r,b are positive. The explicit magic constant is 11r+3b+6.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20701-even-cycle-book-labels?expand=1&title=%5BFORM-20701%5D+Solution%3A+Super+edge-magic+labels+for+Swita%E2%80%99s+even-square+cycle+books&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20701%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20701%2Faghilliotti-even-cycle-book-labels.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0ASolves+Swita+et+al.%27s+Problem+1.+Every+mixed+cycle+book+with+2r+square+pages+and+b+triangular+pages+has+a+super+edge-magic+total+labeling+when+r%2Cb+are+positive.+The+explicit+magic+constant+is+11r%2B3b%2B6.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+in+the+artifact+directory.+Lean+book_super_edge_magic+proves+both+label+bijections+and+all+totals+on+the+actual+source+graph.+PR+%23957+treats+odd-square+Problem+2.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20701-even-cycle-book-labels-form.md)

### FORM-20127 · Solution: Characterize Helly circle split composition

**Points if merged** · 500 (solution)

Answers Durán–Grippo–Safe Problem 8. Split composition preserves Helly circle graphs exactly when the two marker neighborhoods have no opposing adjacent and nonadjacent pairs.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20127-helly-circle-split-tree-verified?expand=1&title=%5BFORM-20127%5D+Solution%3A+Characterize+Helly+circle+split+composition&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20127%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20127%2Faghilliotti-helly-circle-split-tree.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Dur%C3%A1n%E2%80%93Grippo%E2%80%93Safe+Problem+8.+Split+composition+preserves+Helly+circle+graphs+exactly+when+the+two+marker+neighborhoods+have+no+opposing+adjacent+and+nonadjacent+pairs.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20127%2Fartifacts%2Faghilliotti-helly-circle-split-tree%2FSplitComposition.lean.+It+checks+the+full+arbitrary-graph+diamond+criterion.+The+written+proof+uses+the+published+Bouchet+and+Daligault%E2%80%93Gon%C3%A7alves%E2%80%93Rao+bridges.+The+tree+corollary+is+supplemental.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20127-helly-circle-split-tree-form.md)

### FORM-21572 · Spec audit: Specify the lagged noise moments needed for stability

**Points if merged** · 50 (spec audit)

Identifies the lagged conditional noise moments missing from Eq. (1.2) and needed in Appendix A.3. An exact counterexample under the printed marginal moments shows why the specification must disambiguate the noise law.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21572-spec-audit-lagged-noise-moments?expand=1&title=%5BFORM-21572%5D+Spec+audit%3A+Specify+the+lagged+noise+moments+needed+for+stability&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+spec_audit%0A-+%2A%2AProblem%3A%2A%2A+FORM-21572%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21572%2Faghilliotti-spec-audit-lagged-noise-moments.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AIdentifies+the+lagged+conditional+noise+moments+missing+from+Eq.+%281.2%29+and+needed+in+Appendix+A.3.+An+exact+counterexample+under+the+printed+marginal+moments+shows+why+the+specification+must+disambiguate+the+noise+law.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Spec+audit%0A-+%5Bx%5D+Spec+loophole+documented.%0A-+%5Bx%5D+Proposed+fix+supplied.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21572%2Fartifacts%2Faghilliotti-spec-audit-lagged-noise-moments%2FLiteralNoise.lean%60.+Eq.+%281.2%29+gives+marginal+moments.+Appendix+A.3+uses+conditional+moments+at+the+lag.+AUDIT.md+proposes+exact+replacement+hypotheses+and+supplies+a+deterministic-history+witness.+Run+the+repository+Lean+checker+on+LiteralNoise.lean+for+the+general+exact+counterexample+under+the+printed+conditions.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21572-spec-audit-lagged-noise-moments-form.md)

### FORM-21786 · Solution: Determine the carries and base divisibility of symmetric palintiples

**Points if merged** · 500 (solution)

[PR #721](https://github.com/Okidoki9903/unsolved-science/pull/721) is an audit of the source and separates the 1089 theorem. This result proves the symmetric-carry questions.

Resolves Holt’s two symmetric-carry questions: every symmetric palintiple has base divisible by the multiplier plus one and all carries equal zero or the multiplier minus one.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21786-symmetric-palintiple-carries?expand=1&title=%5BFORM-21786%5D+Solution%3A+Determine+the+carries+and+base+divisibility+of+symmetric+palintiples&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21786%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21786%2Faghilliotti-symmetric-palintiple-carries.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AResolves+Holt%E2%80%99s+two+symmetric-carry+questions%3A+every+symmetric+palintiple+has+base+divisible+by+the+multiplier+plus+one+and+all+carries+equal+zero+or+the+multiplier+minus+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21786%2Fartifacts%2Faghilliotti-symmetric-palintiple-carries%2FSymmetricCarries.lean%60.+Lean+finite_symmetric_palintiple+derives+carry+bounds+and+checks+reflected+indexing+for+the+full+source+claims.+Merged+%23721+is+the+prior+spec+audit+and+distinguishes+the+1089+theorem.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21786-symmetric-palintiple-carries-form.md)

### FORM-20603 · Solution: Nielsen beta Problem 1 at every derivative order

**Points if merged** · 500 (solution)

Answers Nielsen beta Problem 1 for every derivative order. The ratio x beta^(n+1)(x)/beta^(n)(x) is neither increasing nor decreasing on x>0. Lean proves that the gap below -(n+1) is strictly positive and that it is bounded above by 2(n+1)min(x,1/x).

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20603-nielsen-beta-ratio-shape-reviewed?expand=1&title=%5BFORM-20603%5D+Solution%3A+Nielsen+beta+Problem+1+at+every+derivative+order&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20603%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20603%2Faghilliotti-nielsen-beta-ratio-shape.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AAnswers+Nielsen+beta+Problem+1+for+every+derivative+order.+The+ratio+x+beta%5E%28n%2B1%29%28x%29%2Fbeta%5E%28n%29%28x%29+is+neither+increasing+nor+decreasing+on+x%3E0.+Lean+proves+that+the+gap+below+-%28n%2B1%29+is+strictly+positive+and+that+it+is+bounded+above+by+2%28n%2B1%29min%28x%2C1%2Fx%29.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20603%2Fartifacts%2Faghilliotti-nielsen-beta-ratio-shape%2FNielsen.lean%60.+Source+%C2%A72%289%29.+Theorem+3+treats+n%3D1.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20603-nielsen-beta-ratio-shape-form.md)

### FORM-21075 · Solution: Abobala’s cyclic MH games of orders eight and nine have no forcing winner

**Points if merged** · 500 (solution)

Refutes Abobala's assertion that C8 is an MH group and settles the undecided C9 game. Neither group has a forcing winner. Also resolves all four named order-eight examples and classifies all groups through order ten.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21075-mh-group-small-orders-reviewed?expand=1&title=%5BFORM-21075%5D+Solution%3A+Abobala%E2%80%99s+cyclic+MH+games+of+orders+eight+and+nine+have+no+forcing+winner&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21075%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21075%2Faghilliotti-mh-group-small-orders.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%2C+C%2B%2B20+exact+enumeration%0A%0A%23%23%23+Summary%0ARefutes+Abobala%27s+assertion+that+C8+is+an+MH+group+and+settles+the+undecided+C9+game.+Neither+group+has+a+forcing+winner.+Also+resolves+all+four+named+order-eight+examples+and+classifies+all+groups+through+order+ten.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+and+the+independent+C%2B%2B20+census+in+the+artifact+directory.+Lean+checks+the+quantified+recurrence+and+named+order-eight+and+order-nine+games.+Both+tie+rules+agree.+The+general+unbounded+Problems+1+and+2+remain+open.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21075-mh-group-small-orders-form.md)

### FORM-21168 · Solution: Counterexamples on local primitive degrees and irreducible tensors

**Points if merged** · 500 (solution)

[PR #1846](https://github.com/Okidoki9903/unsolved-science/pull/1846) specifies maximum primitive degree Question 4.1. This result settles local-degree Question 4.2 and Conjecture 4.5.

Disproves Yuan, He and You's Question 4.2 and Conjecture 4.5. Primitive order-three tensors have arbitrarily large gaps in their local degree sets, and an irreducible tensor can have a successful singleton and a periodic singleton.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21168-primitive-tensor-counterexamples?expand=1&title=%5BFORM-21168%5D+Solution%3A+Counterexamples+on+local+primitive+degrees+and+irreducible+tensors&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21168%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21168%2Faghilliotti-primitive-tensor-counterexamples.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0ADisproves+Yuan%2C+He+and+You%27s+Question+4.2+and+Conjecture+4.5.+Primitive+order-three+tensors+have+arbitrarily+large+gaps+in+their+local+degree+sets%2C+and+an+irreducible+tensor+can+have+a+successful+singleton+and+a+periodic+singleton.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+manuscript+gives+both+exact+constructions%2C+the+extension+to+arbitrary+order%2C+and+the+classification+of+successful+singleton+counts.+Run+python3+verify.py+from+the+artifact+directory.+Its+README+gives+the+pinned+Lean+command+for+the+parametric+gap+proof+and+the+irreducible+three-dimensional+counterexample.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21168-primitive-tensor-counterexamples-form.md)

### FORM-21135 · Solution: Chebyshev polynomials with no compact orthogonality measure in Problem 5.3

**Points if merged** · 500 (solution)

[PR #1842](https://github.com/Okidoki9903/unsolved-science/pull/1842) specifies Markov-exponent Problem 4.4. This result answers Chebyshev orthogonality Problem 5.3.

Answers Problem 5.3 negatively. An explicit coefficient norm has unique monic Chebyshev polynomials in every degree, yet no compactly supported probability measure makes even the positive-degree minimizers pairwise orthogonal.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21135-chebyshev-orthogonality?expand=1&title=%5BFORM-21135%5D+Solution%3A+Chebyshev+polynomials+with+no+compact+orthogonality+measure+in+Problem+5.3&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21135%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21135%2Faghilliotti-chebyshev-orthogonality.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%0A%0A%23%23%23+Summary%0AAnswers+Problem+5.3+negatively.+An+explicit+coefficient+norm+has+unique+monic+Chebyshev+polynomials+in+every+degree%2C+yet+no+compactly+supported+probability+measure+makes+even+the+positive-degree+minimizers+pairwise+orthogonal.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21135%2Fartifacts%2Faghilliotti-chebyshev-orthogonality%2FCounterexample.lean%60.+Lean+checks+the+norm%2C+unique+minimizers%2C+and+failure+of+orthogonality+for+every+compact+probability+measure.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21135-chebyshev-orthogonality-form.md)

### FORM-21111 · Solution: Planar polynomial disproves eventual spectral convergence domain inclusion in Problem 2.4

**Points if merged** · 500 (solution)

Answers Berinde–Mărușter–Rus Problem 2.4 negatively. A planar polynomial has a fixed point with strictly decreasing spectral radii of the iterate derivatives, while a point on a two-cycle belongs to every odd convergence domain and to no even one.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21111-spectral-convergence-domains?expand=1&title=%5BFORM-21111%5D+Solution%3A+Planar+polynomial+disproves+eventual+spectral+convergence+domain+inclusion+in+Problem+2.4&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21111%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21111%2Faghilliotti-spectral-convergence-domains.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Berinde%E2%80%93M%C4%83ru%C8%99ter%E2%80%93Rus+Problem+2.4+negatively.+A+planar+polynomial+has+a+fixed+point+with+strictly+decreasing+spectral+radii+of+the+iterate+derivatives%2C+while+a+point+on+a+two-cycle+belongs+to+every+odd+convergence+domain+and+to+no+even+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Python+checks+16+exact+odd-even+pairs.+Lean+proves+the+counterexample+for+every+iterate.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21111-spectral-convergence-domains-form.md)

### ARXC-30042 · Solution: Problem 17: prove all nine rook-walk diagonal recurrences

**Points if merged** · 500 (solution)

[PR #998](https://github.com/Okidoki9903/unsolved-science/pull/998) audits catalog taxonomy and proposes a benchmark. This result proves the original Problem 17 recurrence identities.

Solves Chen and Kauers’s Problem 17 by proving all nine conjectured rook-diagonal recurrences in dimensions 4–12. A d-dimensional moment transition gives polynomial row certificates, checked against the original Mathematica coefficients in every dimension.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30042-rook-diagonal-recurrences?expand=1&title=%5BARXC-30042%5D+Solution%3A+Problem+17%3A+prove+all+nine+rook-walk+diagonal+recurrences&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30042%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30042%2Faghilliotti-rook-diagonal-recurrences.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+C%2B%2B+prime-field+elimination%0A%0A%23%23%23+Summary%0ASolves+Chen+and+Kauers%E2%80%99s+Problem+17+by+proving+all+nine+conjectured+rook-diagonal+recurrences+in+dimensions+4%E2%80%9312.+A+d-dimensional+moment+transition+gives+polynomial+row+certificates%2C+checked+against+the+original+Mathematica+coefficients+in+every+dimension.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A-+No+registered+verifier.+Manual+statement+review.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+all+nine+polynomial+identities+and+n%3D0.+The+proof+gives+commands+for+original+Mathematica+comparison+and+prime-field+rank.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30042-rook-diagonal-recurrences-form.md)

## Evidence review hold

- **ARXC-30020** · The written hardness proof was reviewed. Lean checks supporting statements, and the finite replay checks test instances. Full proof or exact verification of the stated equivalence is pending. [Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/45bea4b8eff19b278367357bb0c06f7905b10e4b)
- **ARXC-30062** · The written scheduling proof was reviewed. The checked artifacts cover supporting statements, with the full proof or exact verification of the stated theorem pending. [Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/6119c0b85ebd5a50d85464820c600f57054e5ace)
- **FORM-20509** · The written Gaussian spectral limit proof was reviewed. Lean covers supporting lemmas. Full formal proof or exact verification of the stated limit is pending. [Research branch snapshot](https://github.com/aghilliotti/unsolved-science/tree/52b3459eb930158c4c15fe7059f39b17a2b5a5af)

### FORM-20733 · Solution: Disprove the lagged Borel–Cantelli implication for m ≥ 3

**Points if merged** · 500 (solution)

Disproves Chandra and Rosalsky’s lagged summability implication for every open lag m ≥ 3. Lean verifies measurable events whose lagged product series converges and whose two marginal series both diverge.

[Evidence review hold](FORM-20733-lagged-borel-cantelli-form.md)

### FORM-21125 · Solution: Exact Gabriel circle range counting with linear storage

**Points if merged** · 500 (solution)

Solves the stated sub-n^(1/2+epsilon) Gabriel circle range-counting target. The exact union count takes O(sqrt n) query time with high probability, linear storage and O(n log n) expected preprocessing. A deterministic option also meets the target.

[Evidence review hold](FORM-21125-gabriel-union-counting-form.md)

### ARXM-30096 · Solution: Solve Problem 11.5 on the two-color centerpole number of F2

**Points if merged** · 500 (solution)

Answers Banakh’s Problem 11.5: the two-color centerpole number of the rank-two free group is four. The centers 1, a, b and ab force arbitrarily distant odd closed reflection walks. For any three centers, a rank-two core graph involution bounds the vertices of all simple odd reflection cycles, giving a two-coloring outside a finite set.

[Evidence review hold](ARXM-30096-free-group-centerpoles-form.md)

### FORM-21810 · Solution: Finite total mass characterizes measure-valued diffraction classes

**Points if merged** · 500 (solution)

Answers the measure-valuedness question restated in Terauds's Section 3. All phase processes admit almost-sure Radon realizations exactly when the total pure-point diffraction mass is finite.

[Evidence review hold](FORM-21810-diffraction-finite-mass-form.md)

### FORM-21537 · Solution: An induced obstruction for every bar visibility parameter

**Points if merged** · 500 (solution)

Answers Ghosh–Goswami Open Problem 20 and both induced-obstruction questions of Hartke–Vandenbussche–Wenger. A five-cycle joined to 12,601 independent vertices is forbidden as an induced subgraph for every bar visibility parameter, though all its triangle-free induced subgraphs are planar.

[Evidence review hold](FORM-21537-forbidden-bar-visibility-form.md)

### FORM-20418 · Solution: The exact quorum coloring number of complete multipartite graphs

**Points if merged** · 500 (solution)

Answers Sahbi’s §6 Open Problem 3 by determining the quorum coloring number of every complete multipartite graph.

[Evidence review hold](FORM-20418-multipartite-quorum-coloring-form.md)

### FORM-21885 · Solution: An exact three-negative-step sum for Hill operators

**Points if merged** · 500 (solution)

Answers Djakov and Mityagin's Question 6 with an exact closed form and sharp asymptotic for the signed three-negative-step walk coefficient B3(2m+1). The proposed lower bound fails for every positive constant.

[Evidence review hold](FORM-21885-hill-walk-cancellation-form.md)

### FORM-21785 · Solution: Continuous selectors for p-Amemiya norm attainment

**Points if merged** · 500 (solution)

Answers Wiśła’s Section 3 questions on continuous p-Amemiya norm-attainment selectors. For p=1 the selector criterion survives the no-affine-asymptote weakening, and the tail-growth condition can be omitted for p>1 with the source’s origin condition.

[Evidence review hold](FORM-21785-continuous-amemiya-selectors-form.md)

### FORM-20709 · Solution: Solve Saff's Riesz equilibrium problem on an annulus

**Points if merged** · 500 (solution)

Solves Saff's annulus problem. A positive series of explicit radial integrals gives the Riesz equilibrium density for the entire exponent range, with a geometric total-variation error bound.

[Evidence review hold](FORM-20709-annulus-riesz-density-form.md)

### FORM-20500 · Solution: Sharp universal dimension for fixed-norm analytic 2-isometries

**Points if merged** · 500 (solution)

The least universal host dimension is continuum for analytic rank-one-defect 2-isometries of fixed norm R>1, even with finite-order m-isometric hosts. The unrestricted Question 11 obstruction uses known weighted shifts.

[Evidence review hold](FORM-20500-analytic-universal-dimension-form.md)

### FORM-21841 · Solution: A half-disk product refutes the non-visible cluster-set conjecture

**Points if merged** · 500 (solution)

Disproves Bracci and Ökten’s Conjecture 3.5 using a product of a half disk and a disk. The exact escaping Kobayashi geodesics have distinct endpoint limits whose real segment lies in the boundary while its complex line enters the domain.

[Evidence review hold](FORM-21841-kobayashi-flat-boundary-form.md)

### FORM-21844 · Solution: Root-exponential decay for the composite Hausdorff moment operator

**Points if merged** · 500 (solution)

Answers Gerth and Hofmann’s Open Question 2 by proving matching root-exponential upper and lower singular-value bounds for the exact composite Hausdorff moment operator.

[Evidence review hold](FORM-21844-hausdorff-root-exponential-form.md)

### ARXC-30147 · Solution: Prove half-chromatic-number inapproximability

**Points if merged** · 500 (solution)

Answers the §3.3 hardness question. The half-chromatic number is at least a third of the ordinary chromatic number. Zuckerman's n^(1-epsilon) hardness transfers.

[Evidence review hold](ARXC-30147-metric-chromatic-inapproximability-form.md)

### FORM-21599 · Solution: A closure theorem for inclusive varieties of semigroups

**Points if merged** · 500 (solution)

Gives an exact Birkhoff-type closure theorem for inclusive varieties of semigroups and proves the two stated closure conditions are irredundant.

[Evidence review hold](FORM-21599-inclusive-variety-closure-form.md)

### FORM-20322 · Solution: Disprove eventual simplicity of Laurent truncations

**Points if merged** · 500 (solution)

Refutes Yuan and Liu’s planar conjecture with one bounded Jordan domain whose Laurent sections have transverse crossings infinitely often. Each smooth Jordan domain has eventual polynomial inclusions.

[Evidence review hold](FORM-20322-laurent-truncation-crossings-form.md)

### FORM-21731 · Solution: Two geometric sequences with incompatible convergence

**Points if merged** · 500 (solution)

Disproves Murase and Ohta's general assertion about simultaneous geometric convergence by constructing a computable real y between 2 and 3 whose powers are incompatible with powers of 2 in every Hausdorff group topology coarser than Euclidean.

[Evidence review hold](FORM-21731-incompatible-geometric-convergence-form.md)

### FORM-21941 · Solution: Characterize intervals in countable Cantor sums

**Points if merged** · 500 (solution)

Answers Jacob’s §4.2 Question 2 with exact criteria for interval sums and finite unions of intervals in the original Cantor parameters.

[Evidence review hold](FORM-21941-countable-cantor-sum-intervals-form.md)

### FORM-21707 · Solution: A normal number whose additive perturbation has persistent discrepancy

**Points if merged** · 500 (solution)

Disproves De Koninck and Kátai's conjecture in every integer base q: a q-normal number admits a single completely additive perturbation with discrepancy at least 1−1/q for every sample size.

[Evidence review hold](FORM-21707-additive-normality-counterexample-form.md)

### ARXC-30060 · Solution: Settle emptiness and equivalence with data-independent heads

**Points if merged** · 500 (solution)

Answers §4.2 item (2) on decidability. Equivalence and nonemptiness are undecidable already for deterministic one-way finite automata with two data-independent heads on a fixed schedule. A queue certificate is verified by one head reading pops and a second head checking the two outputs per step. Both problems are decidable with one head.

[Evidence review hold](ARXC-30060-oblivious-head-decidability-form.md)

### FORM-21936 · Solution: Disprove the zeta-fiber bound in Challenge 2.2

**Points if merged** · 500 (solution)

Disproves Katz's Challenge 2.2 in every fixed genus at least ten by finding Frobenius polynomial fibers of size at least a positive power of the field size in characteristic two.

[Evidence review hold](FORM-21936-supersingular-zeta-fibers-form.md)

### ARXC-30055 · Solution: Determine when paired cycle signs minimize spectral radius

**Points if merged** · 500 (solution)

Answers the question after Proposition 3.27. On a nine-vertex cactus of equal odd cycles, every opposite-sign pairing has radius above 8/3 while one unpaired signature has radius below 8/3. When all cycles share one vertex, opposite-sign pairing is optimal. A Schur-complement calculation characterizes all minimizing signatures of mixed-length bouquets.

[Evidence review hold](ARXC-30055-paired-cycle-signings-form.md)

### FORM-21871 · Solution: Classify recurrence of the anisotropic planar walk

**Points if merged** · 500 (solution)

Gives a necessary and sufficient recurrence criterion for the full row-anisotropic planar walk in Question 1 and disproves the suggested converse to the paper's sufficient test.

[Evidence review hold](FORM-21871-anisotropic-walk-recurrence-form.md)

### ARXC-30114 · Solution: Resolve the returning nondeterministic reversal question

**Points if merged** · 500 (solution)

Answers the open returning nondeterministic reversal question in Kutrib, Malcher and Wendlandt's Table 1. A five-state returning DFA recognizes a language whose reverse no returning NFA with translucent letters recognizes. Position constraints force an arbitrarily long unary prefix to be read before comparison, which yields a pumping contradiction.

[Evidence review hold](ARXC-30114-translucent-reversal-form.md)

### FORM-21046 · Solution: Disprove the two proposed embedding minima

**Points if merged** · 500 (solution)

Disproves both proposed Steiner embedding minima in Section 6 and proves exact feasibility thresholds for two and four extra points, plus the exact minimum in two infinite parameter families.

[Evidence review hold](FORM-21046-steiner-embedding-minima-form.md)

### FORM-21940 · Solution: Decide just touching from invariant digit lattices

**Points if merged** · 500 (solution)

Gives an invariant-subspace test for when a digit system is just touching in the source's matrix class and an elementary diagonal counterexample to sufficiency of coordinatewise gcd one.

[Evidence review hold](FORM-21940-invariant-subspaces-for-jtcs-form.md)

### FORM-21190 · Solution: Characterize agreement and properness of belief compositions

**Points if merged** · 500 (solution)

Answers Kratochvíl and Jiroušek’s Open Problems 1 and 2. An overlap-set kernel gives necessary and sufficient input conditions for D/F agreement and for a proper D-composition under the original signed convention.

[Evidence review hold](FORM-21190-belief-composition-overlap-form.md)

### FORM-21139 · Solution: Narrow both bounds for grid obstruction sets

**Points if merged** · 500 (solution)

Answers Gasarch's Section 3, item 2 request to narrow both bounds on the number of minimal grids with no rectangle-free c-coloring. A cyclic matching schedule gives at least 2 floor(c/2) obstructions. An antichain split and a column pair-count bound give O(c^(61/40)) obstructions for all c, and O(c^(3/2)) when c is a prime power.

[Evidence review hold](FORM-21139-grid-obstruction-count-bounds-form.md)

### FORM-21147 · Solution: Resolve the sensor capacity transition in the Bernoulli model

**Points if merged** · 500 (solution)

Disproves the proposed first-order transition in Murayama and Davis’s ideal Bernoulli model. Under their increasing capacity law the global error infimum occurs as individual rates vanish for every interior noise value. The exact fixed-capacity comparison has a continuous threshold.

[Evidence review hold](FORM-21147-sensor-capacity-transition-form.md)

### FORM-20629 · Solution: A strongly convex function with no Hessian limit at the origin

**Points if merged** · 500 (solution)

Answers the finite-dimensional second-order existence question after equation (2). An everywhere twice Fréchet differentiable, globally strongly convex function on the real plane has no Hessian limit at the origin.

[Evidence review hold](FORM-20629-discontinuous-hessian-form.md)

### FORM-21022 · Solution: Compute all exact parking-count moments for trees and mappings

**Points if merged** · 500 (solution)

Computes every exact raw moment of the parking-function count on a random rooted labelled tree and on a uniformly random mapping, covering the two versions of the higher-moment question in Srakar and Lackner–Panholzer.

[Evidence review hold](FORM-21022-exact-parking-moments-form.md)

### FORM-21145 · Solution: Resolve common-channel Gramian and Boltzmann clustering

**Points if merged** · 500 (solution)

Proves that a deterministic common channel maximizes pairwise mutual information for Gramian and Euclidean Boltzmann data. A certified 17-point metric disproves the analogous assertion for arbitrary metrics.

[Evidence review hold](FORM-21145-pairwise-clustering-optimality-form.md)

### FORM-21948 · Solution: Classify five properties of all paired-color tantrix graphs

**Points if merged** · 500 (solution)

Answers the Eulerian, bipartiteness, planarity, vertex-coloring, and edge-coloring questions for loopless tantrix graphs with two endpoints per color. Treats all numbers of colors, with either rotation or reflection equivalence and either including or deleting all-opposite arrangements. Gives the exact bipartition sizes and proves connectivity.

[Evidence review hold](FORM-21948-tantrix-bipartite-eulerian-form.md)

### FORM-21010 · Solution: Solve Ibn al-Khawwām’s sixth problem for rational targets

**Points if merged** · 500 (solution)

Solves Ibn al-Khawwām’s sixth problem for every rational target. A cubic denominator test and one integer binary search decide existence and reconstruct the unique unordered pair. The sole integer target is 28, from 1+9.

[Evidence review hold](FORM-21010-ibn-al-khawwam-sixth-form.md)

### FORM-21012 · Solution: Prove the sharp Chatterjea range in generalized Branciari spaces

**Points if merged** · 500 (solution)

Solves Kostić’s Problem 1 by proving the Chatterjea fixed point theorem on complete generalized Branciari spaces for every constant below 1/2. The integer shift gives an exact counterexample at 1/2.

[Evidence review hold](FORM-21012-sharp-chatterjea-constant-form.md)

### FORM-20258 · Solution: Disprove universal Dedekind-complete lattice algebra extensions

**Points if merged** · 500 (solution)

Answers Wickstead’s Problem 12 negatively. Any proposed Dedekind-complete universal extension of the convergent sequences would give two distinct lattice algebra extensions of the ordinary limit map to the real numbers.

[Evidence review hold](FORM-20258-no-universal-dedekind-extension-form.md)

### FORM-20415 · Solution: Prove the tripartite and multipartite line-completion conjectures

**Points if merged** · 500 (solution)

Proves Bagga and Beineke's eight displayed tripartite line-completion formulas and their proposed extensions to any number of parts of the theorems for all-even sizes and for equal odd sizes. The smaller side bounds the common edge count by a balanced Turán number. In the one exceptional tripartite pattern the sharp value is one less.

[Evidence review hold](FORM-20415-multipartite-line-completion-form.md)

### FORM-20857 · Solution: Solve Question 15 on principal nil evolution algebras

**Points if merged** · 500 (solution)

Answers Question 15 for evolution algebras of arbitrary Hamel dimension over every field. Acyclicity characterizes principal nil, and the longest directed path length determines the exact common exponent when bounded. The Hilbert extension corrects the cited counterexample.

[Evidence review hold](FORM-20857-principal-nil-evolution-algebras-form.md)

### FORM-21205 · Solution: Disprove convexity of fixed-mass vector subrange closures

**Points if merged** · 500 (solution)

Answers Sofi’s Problem 2.23 negatively by constructing a nonatomic vector measure with convex norm closure on every restricted range whose fixed-mass subrange misses the midpoint of two attainable values by positive distance.

[Evidence review hold](FORM-21205-nonconvex-vector-subrange-form.md)

### ARXC-30100 · Solution: Decide cyclic equality for complete length-reducing rewriting systems

**Points if merged** · 500 (solution)

Answers Kfoury's Open Problem 37 for the finite chains of transpositions in Definition 36. In every finite complete strictly length-reducing system, a path connecting cyclic words can be kept at or below the maximum of the two input lengths and twice the maximum left-side length minus two. Bounded graph connectivity decides the relation.

[Evidence review hold](ARXC-30100-cyclic-equality-decidable-form.md)

### FORM-20457 · Solution: Characterize basic-move connectivity with positive margins

**Points if merged** · 500 (solution)

Answers Yoshida’s structural-zero Problem 4. For each fixed set of positive finite cell capacities, basic moves connect all positive-margin fibers exactly for chordal bipartite allowed-cell graphs. For unbounded cells, padded induced-cycle probes give a finite equivalent condition with sharp total-count cutoff I+J−3.

[Evidence review hold](FORM-20457-positive-margin-connectivity-form.md)

### FORM-21827 · Solution: Determine the sharp heat Chernoff rates for both cusp families

**Points if merged** · 500 (solution)

Determines the exact fixed-time uniform convergence rate of the original heat Chernoff schemes for both cusp families studied by Katalova, Nikbakht and Remizov. It proves a nonconstant phase dependence for the normalized periodic error when lattice aliases dominate.

[Evidence review hold](FORM-21827-sharp-heat-chernoff-cusp-rates-form.md)

### FORM-21238 · Solution: Characterize equality for label-induced chromatic numbers

**Points if merged** · 500 (solution)

Answers Arumugam et al.'s Problems 3.1 and 3.2 with graph-only characterizations for positive edge or vertex labels. The vertex case uses independent-set color counts and the convex hull of their neighborhood differences. The edge case uses alternating color counts on even closed walks. Both total-label equalities hold for every graph.

[Evidence review hold](FORM-21238-label-induced-coloring-equalities-form.md)

### ARXM-30044 · Solution: Construct a right but not left omega-bounded paratopological group

**Points if merged** · 500 (solution)

Answers Guran’s Problem 10 negatively. An action on a lexicographically ordered union of rational blocks gives a Hausdorff paratopological group that is right omega-bounded and fails left omega-boundedness.

[Evidence review hold](ARXM-30044-right-omega-narrow-form.md)

### FORM-21194 · Solution: Determine the bounded-height rectangular island maximum

**Points if merged** · 500 (solution)

Gives an exact transfer formula for the maximum bounded-height rectangular island count at all dimensions and heights. Finite certificates give explicit formulas for every length with four or five rows at height three.

[Evidence review hold](FORM-21194-bounded-height-rectangular-islands-form.md)

### FORM-21801 · Solution: Resolve the planar Nelder–Mead convexity-relaxation question

**Points if merged** · 500 (solution)

Resolves the planar convexity-relaxation question in Galántai's Section 7: both Nelder–Mead variants have equal limiting vertex values on every bounded-below upper-semicontinuous quasiconvex objective. A lower-semicontinuous quasiconvex objective with perpetual shrink gives unequal limits.

[Evidence review hold](FORM-21801-planar-quasiconvex-nelder-mead-form.md)

### FORM-21120 · Solution: Prove sharp complement bounds for twelve matching parameters

**Points if merged** · 500 (solution)

Answers the survey's §6 Nordhaus–Gaddum question with sharp lower and upper bounds on the sum and product of all twelve defined maximum P-matching parameters of a graph and its complement. The proof gives extremal constructions for every order and covers the irredundant, neighborhood, and six classical matching variants.

[Evidence review hold](FORM-21120-sharp-matching-complement-bounds-form.md)

### FORM-20339 · Solution: Determine the maximum line concurrence in a tangential polygon

**Points if merged** · 500 (solution)

Solves Smarandache's Open Problem 2.2 for convex circumscribed n-gons. The maximum number of concurrent distinct diagonals and allowed contact chords is n for even n and n−2 for odd n. A projective normalization gives the upper bound, and rational contact sets attain it at every order n≥4.

[Evidence review hold](FORM-20339-tangential-concurrence-form.md)

### FORM-21039 · Solution: Solve Sendra’s characteristic-height cardinality question

**Points if merged** · 500 (solution)

Gives an exact formula for the number of upper Hessenberg Toeplitz Bohemian matrices at every characteristic height and order, answering the cardinality question in Sendra's Sections 5 and 7. It also determines the sharp order threshold for stabilization of the cumulative count at each height at least six.

[Evidence review hold](FORM-21039-exact-height-cardinalities-form.md)

## Fork verification pending

## Open

### FORM-20436 · Solution: Classify local multiset dimension of bicyclic theta graphs

**Points if merged** · 500 (solution)

[View upstream PR #1242](https://github.com/Okidoki9903/unsolved-science/pull/1242)

### FORM-21192 · Solution: Counterexample to Beeler's chorded odd cycle peg-solitaire conjecture

**Points if merged** · 500 (solution)

[View upstream PR #1244](https://github.com/Okidoki9903/unsolved-science/pull/1244)

### FORM-21178 · Solution: Construct L-nested path designs at all eight missing orders

**Points if merged** · 500 (solution)

[View upstream PR #1246](https://github.com/Okidoki9903/unsolved-science/pull/1246)

### FORM-20408 · Solution: Exclude a proposed vertex of the four-dimensional torus coloring region

**Points if merged** · 500 (solution)

[View upstream PR #1123](https://github.com/Okidoki9903/unsolved-science/pull/1123)

### ARXM-30037 · Solution: Prove Minkowski indecomposability of every FFS3 realization

**Points if merged** · 500 (solution)

[PR #842](https://github.com/Okidoki9903/unsolved-science/pull/842) addresses Eberhard’s §4 question under the same catalog ID. Separate credit for Yost’s §3 result is subject to the repository’s whole-ID rule.

[View upstream PR #1256](https://github.com/Okidoki9903/unsolved-science/pull/1256)

### FORM-20333 · Disprove the graph-energy maximizer in Conjecture 5.13

**Points if merged** · 500 (solution)

[View upstream PR #989](https://github.com/Okidoki9903/unsolved-science/pull/989)

### ARXM-30062 · Disprove equivalence of 1-almost-greedy and 1-semi-greedy bases in Question 4

**Points if merged** · 500 (solution)

[View upstream PR #990](https://github.com/Okidoki9903/unsolved-science/pull/990)

### FORM-21183 · Solution: Classify Coman’s Fermat Conjectures 21–24 under both conventions

**Points if merged** · 500 (solution)

[View upstream PR #1254](https://github.com/Okidoki9903/unsolved-science/pull/1254)

### FORM-21036 · Classify metric dimension under positive edge weights and perturbations

**Points if merged** · 500 (solution)

[View upstream PR #996](https://github.com/Okidoki9903/unsolved-science/pull/996)

### ARXM-30020 · Prove the sharp order-27 stability threshold in Holtz–Schneider Problem 3a(i)

**Points if merged** · 500 (solution)

[PR #606](https://github.com/Okidoki9903/unsolved-science/pull/606) addresses Problem 3c under the same catalog ID. Separate credit for Problem 3a(i) is subject to the repository’s whole-ID rule.

[View upstream PR #1003](https://github.com/Okidoki9903/unsolved-science/pull/1003)

### FORM-20154 · Count marked standard Young tableaux in Han’s Problem 6.2

**Points if merged** · 500 (solution)

[View upstream PR #1005](https://github.com/Okidoki9903/unsolved-science/pull/1005)

### ARXC-30050 · Solution: Determine the sharp P-gadget sizes in Gutin–Kim Conjecture 3.1

**Points if merged** · 500 (solution)

[PR #616](https://github.com/Okidoki9903/unsolved-science/pull/616) addresses Conjecture 5.4 under the same catalog ID. Separate credit for Conjecture 3.1 is subject to the repository’s whole-ID rule.

[View upstream PR #1258](https://github.com/Okidoki9903/unsolved-science/pull/1258)

### FORM-20656 · Solution: Prove that all infinite cardinals occur as group packing numbers

**Points if merged** · 500 (solution)

[View upstream PR #1248](https://github.com/Okidoki9903/unsolved-science/pull/1248)

### FORM-20756 · Solution: Disprove Skaskiv and Zadorozhna’s sharp constant conjecture

**Points if merged** · 500 (solution)

[View upstream PR #1251](https://github.com/Okidoki9903/unsolved-science/pull/1251)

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
