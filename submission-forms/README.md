# Unsolved Science submission forms

Each primary link fills in one upstream pull request’s title and description. Use the short link and copy block if needed. The submission record credits **@aghilliotti**. The site awards points after upstream review and merge.

[Ready-to-submit table (55)](ready-to-submit.md) · [Other open upstream PRs (7)](upstream-pr-directory.md)

## Ready to submit

### FORM-20418 · Solution: The exact quorum coloring number of complete multipartite graphs

**Points if merged** · 500 (solution)

[PR #941](https://github.com/Okidoki9903/unsolved-science/pull/941) audits prior results and §6 Question 4. This result answers §6 Question 3 on complete multipartite graphs.

Answers Sahbi’s §6 Open Problem 3 by determining the quorum coloring number of every complete multipartite graph.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20418-multipartite-quorum-coloring?expand=1&title=%5BFORM-20418%5D+Solution%3A+The+exact+quorum+coloring+number+of+complete+multipartite+graphs&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20418%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20418%2Faghilliotti-multipartite-quorum-coloring.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AAnswers+Sahbi%E2%80%99s+%C2%A76+Open+Problem+3+by+determining+the+quorum+coloring+number+of+every+complete+multipartite+graph.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Targets+Sahbi%E2%80%99s+%C2%A76+Open+Problem+3.+The+proof+handles+all+even+orders+and+uses+the+odd-part+obstruction+only+for+odd+order.+It+credits+locally+balanced+partitions+and+known+star%2Fbipartite+cases.+An+independent+exact+checker+enumerates+all+96+shapes+through+order+nine.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20418-multipartite-quorum-coloring-form.md)

### FORM-21885 · Solution: An exact three-negative-step sum for Hill operators

**Points if merged** · 500 (solution)

[PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860) audits Proposition 3(a). This result answers Question 6 on the three-negative-step coefficient.

Answers Djakov and Mityagin's Question 6 with an exact closed form and sharp asymptotic for the signed three-negative-step walk coefficient B3(2m+1). The proposed lower bound fails for every positive constant.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21885-hill-walk-cancellation?expand=1&title=%5BFORM-21885%5D+Solution%3A+An+exact+three-negative-step+sum+for+Hill+operators&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21885%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21885%2Faghilliotti-hill-walk-cancellation.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Djakov+and+Mityagin%27s+Question+6+with+an+exact+closed+form+and+sharp+asymptotic+for+the+signed+three-negative-step+walk+coefficient+B3%282m%2B1%29.+The+proposed+lower+bound+fails+for+every+positive+constant.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AIndependent+review+checked+source+%C2%A76+Question+6.+PR+%231860+addresses+Proposition+3%28a%29.+See+proof.md+for+the+full+derivation+and+asymptotic.+HillWalks.lean+checks+the+algebra+and+convolution+cancellation.+Run+python3+verify.py+in+the+artifact+directory+for+exact+walk+checks+by+enumeration+and+rational+dynamic+programming.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21885-hill-walk-cancellation-form.md)

### FORM-21785 · Solution: Continuous selectors for p-Amemiya norm attainment

**Points if merged** · 500 (solution)

Answers Wiśła’s Section 3 questions on continuous p-Amemiya norm-attainment selectors. For p=1 the selector criterion survives the no-affine-asymptote weakening, and the tail-growth condition can be omitted for p>1 with the source’s origin condition.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21785-continuous-amemiya-selectors?expand=1&title=%5BFORM-21785%5D+Solution%3A+Continuous+selectors+for+p-Amemiya+norm+attainment&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21785%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21785%2Faghilliotti-continuous-amemiya-selectors.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Wi%C5%9B%C5%82a%E2%80%99s+Section+3+questions+on+continuous+p-Amemiya+norm-attainment+selectors.+For+p%3D1+the+selector+criterion+survives+the+no-affine-asymptote+weakening%2C+and+the+tail-growth+condition+can+be+omitted+for+p%3E1+with+the+source%E2%80%99s+origin+condition.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21785%2Fartifacts%2Faghilliotti-continuous-amemiya-selectors%2FAttainment.lean%60.+Independent+review+checked+Section+3+and+the+1993+proof%2C+the+weakening+and+nonatomic+perturbation%2C+the+Luxemburg+endpoint%2C+and+the+exact+printed+singleton+counterexample.+Lean+checks+the+scalar+core%3B+the+full+functional-analytic+argument+is+written.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21785-continuous-amemiya-selectors-form.md)

### FORM-20709 · Solution: Solve Saff's Riesz equilibrium problem on an annulus

**Points if merged** · 500 (solution)

Solves Saff's annulus problem. A positive series of explicit radial integrals gives the Riesz equilibrium density for the entire exponent range, with a geometric total-variation error bound.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20709-annulus-riesz-density?expand=1&title=%5BFORM-20709%5D+Solution%3A+Solve+Saff%27s+Riesz+equilibrium+problem+on+an+annulus&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20709%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20709%2Faghilliotti-annulus-riesz-density.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0ASolves+Saff%27s+annulus+problem.+A+positive+series+of+explicit+radial+integrals+gives+the+Riesz+equilibrium+density+for+the+entire+exponent+range%2C+with+a+geometric+total-variation+error+bound.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20709%2Fartifacts%2Faghilliotti-annulus-riesz-density%2FAnnulusContraction.lean%60.+Saff%27s+annulus+question+on+p.+9.+PROOF.md+gives+a+positive+density+series+with+explicit+truncation+error.+Lean+checks+the+return+mass%2C+geometric+tail%2C+and+normalization+inequalities.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20709-annulus-riesz-density-form.md)

### FORM-20500 · Solution: Sharp universal dimension for fixed-norm analytic 2-isometries

**Points if merged** · 500 (solution)

The least universal host dimension is continuum for analytic rank-one-defect 2-isometries of fixed norm R>1, even with finite-order m-isometric hosts. The unrestricted Question 11 obstruction uses known weighted shifts.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20500-analytic-universal-dimension?expand=1&title=%5BFORM-20500%5D+Solution%3A+Sharp+universal+dimension+for+fixed-norm+analytic+2-isometries&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20500%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20500%2Faghilliotti-analytic-universal-dimension.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AThe+least+universal+host+dimension+is+continuum+for+analytic+rank-one-defect+2-isometries+of+fixed+norm+R%3E1%2C+even+with+finite-order+m-isometric+hosts.+The+unrestricted+Question+11+obstruction+uses+known+weighted+shifts.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20500%2Fartifacts%2Faghilliotti-analytic-universal-dimension%2FUniversal.lean%60.+Lean+checks+the+test+shifts+and+phase+orthogonality.+The+written+proof+gives+sharp+dimension+and+the+finite-order+host+reduction.+Prior+weighted+shifts+are+credited.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20500-analytic-universal-dimension-form.md)

### FORM-21841 · Solution: A half-disk product refutes the non-visible cluster-set conjecture

**Points if merged** · 500 (solution)

[PR #1858](https://github.com/Okidoki9903/unsolved-science/pull/1858) is a spec audit of Question 3.10 about landing of geodesic rays. This result disproves Conjecture 3.5.

Disproves Bracci and Ökten’s Conjecture 3.5 using a product of a half disk and a disk. The exact escaping Kobayashi geodesics have distinct endpoint limits whose real segment lies in the boundary while its complex line enters the domain.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21841-kobayashi-flat-boundary?expand=1&title=%5BFORM-21841%5D+Solution%3A+A+half-disk+product+refutes+the+non-visible+cluster-set+conjecture&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21841%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21841%2Faghilliotti-kobayashi-flat-boundary.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ADisproves+Bracci+and+%C3%96kten%E2%80%99s+Conjecture+3.5+using+a+product+of+a+half+disk+and+a+disk.+The+exact+escaping+Kobayashi+geodesics+have+distinct+endpoint+limits+whose+real+segment+lies+in+the+boundary+while+its+complex+line+enters+the+domain.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFor+the+repository+record%2C+run+%60python3+tools%2Funsolved.py+check+submissions%2Fsolutions%2FFORM-21841%2Faghilliotti-kobayashi-flat-boundary.json%60+from+the+repo+root.+Independent+review+checked+exact+%C2%A72+lengths%2C+Def.+3.4+compact+escape+and+endpoint+limits%2C+the+half-plane+chart+and+failure+of+both+alternatives.+The+proof+credits+Example+3.2%E2%80%99s+bidisk+escape+and+explains+why+the+new+flat+boundary+chord+matters.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21841-kobayashi-flat-boundary-form.md)

### FORM-21935 · Solution: Sharp residual stability for double-averaged orbital maps

**Points if merged** · 500 (solution)

Solves Filomat §4 for positive second weights. Sharp original-equation residual bounds hold for both strongly decreasing quadratic and weighted weak convex orbital maps. Uniqueness gives well-posedness.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21935-positive-weight-orbital-stability?expand=1&title=%5BFORM-21935%5D+Solution%3A+Sharp+residual+stability+for+double-averaged+orbital+maps&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21935%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21935%2Faghilliotti-positive-weight-orbital-stability.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ASolves+Filomat+%C2%A74+for+positive+second+weights.+Sharp+original-equation+residual+bounds+hold+for+both+strongly+decreasing+quadratic+and+weighted+weak+convex+orbital+maps.+Uniqueness+gives+well-posedness.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21935%2Fartifacts%2Faghilliotti-positive-weight-orbital-stability%2FOrbitalStability.lean%60.+Lean+checks+both+bounds+and+residual+convergence.+SOLUTION.md+gives+sharpness+examples+and+comparison+with+Zhou+et+al.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21935-positive-weight-orbital-stability-form.md)

### FORM-21844 · Solution: Root-exponential decay for the composite Hausdorff moment operator

**Points if merged** · 500 (solution)

[PR #1680](https://github.com/Okidoki9903/unsolved-science/pull/1680) audits Questions 5–6 on the Hilbert matrix. This result settles Question 2 for the composite operator.

Answers Gerth and Hofmann’s Open Question 2 by proving matching root-exponential upper and lower singular-value bounds for the exact composite Hausdorff moment operator.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21844-hausdorff-root-exponential?expand=1&title=%5BFORM-21844%5D+Solution%3A+Root-exponential+decay+for+the+composite+Hausdorff+moment+operator&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21844%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21844%2Faghilliotti-hausdorff-root-exponential.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AAnswers+Gerth+and+Hofmann%E2%80%99s+Open+Question+2+by+proving+matching+root-exponential+upper+and+lower+singular-value+bounds+for+the+exact+composite+Hausdorff+moment+operator.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60+for+exact+moment%2C+Cauchy+and+dyadic+checks.+The+written+proof+handles+all+indices.+PR+%231680+addresses+Questions+5%E2%80%936+and+leaves+Question+2+open.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21844-hausdorff-root-exponential-form.md)

### ARXC-30147 · Solution: Prove half-chromatic-number inapproximability

**Points if merged** · 500 (solution)

[PR #1451](https://github.com/Okidoki9903/unsolved-science/pull/1451) supplies the comparison lemma with complete and planar applications. [PR #949](https://github.com/Okidoki9903/unsolved-science/pull/949) concerns packing, covering and brambles. This contribution answers the §3.3 inapproximability question. Separate credit is subject to the whole-ID rule.

Answers the §3.3 hardness question. The half-chromatic number is at least a third of the ordinary chromatic number. Zuckerman's n^(1-epsilon) hardness transfers.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30147-chromatic-hardness?expand=1&title=%5BARXC-30147%5D+Solution%3A+Prove+half-chromatic-number+inapproximability&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30147%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30147%2Faghilliotti-metric-chromatic-inapproximability.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+%C2%A73.3+hardness+question.+The+half-chromatic+number+is+at+least+a+third+of+the+ordinary+chromatic+number.+Zuckerman%27s+n%5E%281-epsilon%29+hardness+transfers.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+The+full+proof+passed+independent+review.+Lean+checks+three+deductions.+Credits+%231451+Lemma+1+at+26fbf340c2c83a316913d46ee59ed7c661cb05e7+%28complete+and+planar+bounds%29.+%23949+at+d118ccf4ece8de21a17f6dd12032f25327f35fa2+covers+packing%2C+covering+and+brambles.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30147-metric-chromatic-inapproximability-form.md)

### FORM-20701 · Solution: Super edge-magic labels for Swita’s even-square cycle books

**Points if merged** · 500 (solution)

Solves Swita et al.'s Problem 1. Every mixed cycle book with 2r square pages and b triangular pages has a super edge-magic total labeling when r,b are positive. The explicit magic constant is 11r+3b+6.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20701-even-cycle-book-labels?expand=1&title=%5BFORM-20701%5D+Solution%3A+Super+edge-magic+labels+for+Swita%E2%80%99s+even-square+cycle+books&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20701%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20701%2Faghilliotti-even-cycle-book-labels.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0ASolves+Swita+et+al.%27s+Problem+1.+Every+mixed+cycle+book+with+2r+square+pages+and+b+triangular+pages+has+a+super+edge-magic+total+labeling+when+r%2Cb+are+positive.+The+explicit+magic+constant+is+11r%2B3b%2B6.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Swita+et+al.+%C2%A75+Problem+1.+Formula+and+proof+are+in+PROOF.md.+Lean+checks+the+construction+for+general+parameters.+The+independent+Python+replay+checks+6%2C403+graphs.+Open+PR+%23957+concerns+Problem+2.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20701-even-cycle-book-labels-form.md)

### FORM-21599 · Solution: A closure theorem for inclusive varieties of semigroups

**Points if merged** · 500 (solution)

[PR #1850](https://github.com/Okidoki9903/unsolved-science/pull/1850) specifies Lyapin Notebook Problem 5.3 on embeddings of periodic commutative semigroups. This result proves the inclusive-variety closure theorem.

Gives an exact Birkhoff-type closure theorem for inclusive varieties of semigroups and proves the two stated closure conditions are irredundant.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21599-inclusive-variety-closure?expand=1&title=%5BFORM-21599%5D+Solution%3A+A+closure+theorem+for+inclusive+varieties+of+semigroups&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21599%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21599%2Faghilliotti-inclusive-variety-closure.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AGives+an+exact+Birkhoff-type+closure+theorem+for+inclusive+varieties+of+semigroups+and+proves+the+two+stated+closure+conditions+are+irredundant.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFor+the+repository+record%2C+run+%60python3+tools%2Funsolved.py+check+submissions%2Fsolutions%2FFORM-21599%2Faghilliotti-inclusive-variety-closure.json%60+from+the+repo+root.+The+proof+constructs+a+one-step+selective+quotient+from+countably+many+free-semigroup+evaluations+and+identifies+precisely+the+countably+directed+direct-limit+step.+Independent+source+and+mathematical+review+checked+all+quantifiers%2C+the+empty-word-set+convention+and+the+irredundancy+examples.+Repository+gates+validate+the+record+and+artifact+paths.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21599-inclusive-variety-closure-form.md)

### FORM-21786 · Solution: Determine the carries and base divisibility of symmetric palintiples

**Points if merged** · 500 (solution)

Resolves Holt’s two symmetric-carry questions: every symmetric palintiple has base divisible by the multiplier plus one and all carries equal zero or the multiplier minus one.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21786-symmetric-palintiple-carries?expand=1&title=%5BFORM-21786%5D+Solution%3A+Determine+the+carries+and+base+divisibility+of+symmetric+palintiples&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21786%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21786%2Faghilliotti-symmetric-palintiple-carries.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AResolves+Holt%E2%80%99s+two+symmetric-carry+questions%3A+every+symmetric+palintiple+has+base+divisible+by+the+multiplier+plus+one+and+all+carries+equal+zero+or+the+multiplier+minus+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21786%2Fartifacts%2Faghilliotti-symmetric-palintiple-carries%2FSymmetricCarries.lean%60.+Lean+proves+both+claims.+Independent+review+checked+the+source+and+prime-power+proof.+Merged+%23721+is+the+prior+spec+audit+and+distinguishes+the+1089+theorem.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21786-symmetric-palintiple-carries-form.md)

### FORM-20322 · Solution: Disprove eventual simplicity of Laurent truncations

**Points if merged** · 500 (solution)

Refutes Yuan and Liu’s planar conjecture with one bounded Jordan domain whose Laurent sections have transverse crossings infinitely often. Each smooth Jordan domain has eventual polynomial inclusions.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20322-laurent-truncation-crossings?expand=1&title=%5BFORM-20322%5D+Solution%3A+Disprove+eventual+simplicity+of+Laurent+truncations&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20322%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20322%2Faghilliotti-laurent-truncation-crossings.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0ARefutes+Yuan+and+Liu%E2%80%99s+planar+conjecture+with+one+bounded+Jordan+domain+whose+Laurent+sections+have+transverse+crossings+infinitely+often.+Each+smooth+Jordan+domain+has+eventual+polynomial+inclusions.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20322%2Fartifacts%2Faghilliotti-laurent-truncation-crossings%2FTruncation.lean%60.+Section+5+after+Figure+3.+Lean+checks+an+explicit+transverse+crossing.+PROOF.md+proves+infinitely+many+failures+on+one+domain+and+eventual+validity+for+smooth+domains.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20322-laurent-truncation-crossings-form.md)

### FORM-21731 · Solution: Two geometric sequences with incompatible convergence

**Points if merged** · 500 (solution)

Disproves Murase and Ohta's general assertion about simultaneous geometric convergence by constructing a computable real y between 2 and 3 whose powers are incompatible with powers of 2 in every Hausdorff group topology coarser than Euclidean.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21731-incompatible-geometric-convergence?expand=1&title=%5BFORM-21731%5D+Solution%3A+Two+geometric+sequences+with+incompatible+convergence&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21731%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21731%2Faghilliotti-incompatible-geometric-convergence.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ADisproves+Murase+and+Ohta%27s+general+assertion+about+simultaneous+geometric+convergence+by+constructing+a+computable+real+y+between+2+and+3+whose+powers+are+incompatible+with+powers+of+2+in+every+Hausdorff+group+topology+coarser+than+Euclidean.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFor+the+repository+record%2C+run+%60python3+tools%2Funsolved.py+check+submissions%2Fsolutions%2FFORM-21731%2Faghilliotti-incompatible-geometric-convergence.json%60+from+the+repo+root.+The+reviewed+written+proof+gives+the+exact+rational+construction.+It+credits+Skresanov+for+the+integer-pair+case%2C+plus+Hattori+and+Dobo%C5%A1.+The+command+checks+the+record+only.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21731-incompatible-geometric-convergence-form.md)

### FORM-21941 · Solution: Characterize intervals in countable Cantor sums

**Points if merged** · 500 (solution)

[PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860) audits the known single geometric sequence dichotomy. This result treats countable Cantor sums in §4.2 Question 2.

Answers Jacob’s §4.2 Question 2 with exact criteria for interval sums and finite unions of intervals in the original Cantor parameters.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21941-countable-cantor-sum-intervals?expand=1&title=%5BFORM-21941%5D+Solution%3A+Characterize+intervals+in+countable+Cantor+sums&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21941%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21941%2Faghilliotti-countable-cantor-sum-intervals.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Jacob%E2%80%99s+%C2%A74.2+Question+2+with+exact+criteria+for+interval+sums+and+finite+unions+of+intervals+in+the+original+Cantor+parameters.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21941%2Fartifacts%2Faghilliotti-countable-cantor-sum-intervals%2FGeometricPartition.lean%60.+Lean+verifies+the+strict+digit-cutoff+gap%2C+the+sorted+interval+criterion%2C+and+the+unique+exponent+partition.+The+independently+reviewed+written+proof+gives+the+exact+original-parameter+tests+and+constructions.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21941-countable-cantor-sum-intervals-form.md)

### FORM-21707 · Solution: A normal number whose additive perturbation has persistent discrepancy

**Points if merged** · 500 (solution)

[PR #1853](https://github.com/Okidoki9903/unsolved-science/pull/1853) specifies the separate problem of constructing a real with uniformly vanishing discrepancy. This result refutes sufficiency of q-normality.

Disproves De Koninck and Kátai's conjecture in every integer base q: a q-normal number admits a single completely additive perturbation with discrepancy at least 1−1/q for every sample size.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21707-additive-normality-counterexample?expand=1&title=%5BFORM-21707%5D+Solution%3A+A+normal+number+whose+additive+perturbation+has+persistent+discrepancy&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21707%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21707%2Faghilliotti-additive-normality-counterexample.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ADisproves+De+Koninck+and+K%C3%A1tai%27s+conjecture+in+every+integer+base+q%3A+a+q-normal+number+admits+a+single+completely+additive+perturbation+with+discrepancy+at+least+1%E2%88%921%2Fq+for+every+sample+size.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFor+the+repository+record%2C+run+%60python3+tools%2Funsolved.py+check+submissions%2Fsolutions%2FFORM-21707%2Faghilliotti-additive-normality-counterexample.json%60+from+the+repo+root.+Read+the+independently+reviewed+written+proof+of+leading-digit+cancellation+and+the+all-base+construction.+No+registered+theorem+verifier.+The+proof+credits+related+prior+normal+words.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21707-additive-normality-counterexample-form.md)

### FORM-21075 · Solution: Abobala’s cyclic MH games of orders eight and nine have no forcing winner

**Points if merged** · 500 (solution)

Refutes Abobala's assertion that C8 is an MH group and settles the undecided C9 game. Neither group has a forcing winner. Also resolves all four named order-eight examples and classifies all groups through order ten.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21075-mh-group-small-orders-reviewed?expand=1&title=%5BFORM-21075%5D+Solution%3A+Abobala%E2%80%99s+cyclic+MH+games+of+orders+eight+and+nine+have+no+forcing+winner&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21075%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21075%2Faghilliotti-mh-group-small-orders.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%2C+C%2B%2B20+exact+enumeration%0A%0A%23%23%23+Summary%0ARefutes+Abobala%27s+assertion+that+C8+is+an+MH+group+and+settles+the+undecided+C9+game.+Neither+group+has+a+forcing+winner.+Also+resolves+all+four+named+order-eight+examples+and+classifies+all+groups+through+order+ten.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+%60python3+verify.py%60+and+the+independent+C%2B%2B20+census+in+the+artifact+directory.+Lean+checks+the+quantified+recurrence+and+named+order-eight+and+order-nine+games.+Both+identity+tie-break+readings+agree.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21075-mh-group-small-orders-form.md)

### ARXC-30060 · Solution: Settle emptiness and equivalence with data-independent heads

**Points if merged** · 500 (solution)

Answers §4.2 item (2) on decidability. Equivalence and nonemptiness are undecidable already for deterministic one-way finite automata with two data-independent heads on a fixed schedule. A queue certificate is verified by one head reading pops and a second head checking the two outputs per step. Both problems are decidable with one head.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30060-oblivious-head-decidability?expand=1&title=%5BARXC-30060%5D+Solution%3A+Settle+emptiness+and+equivalence+with+data-independent+heads&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30060%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30060%2Faghilliotti-oblivious-head-decidability.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+%C2%A74.2+item+%282%29+on+decidability.+Equivalence+and+nonemptiness+are+undecidable+already+for+deterministic+one-way+finite+automata+with+two+data-independent+heads+on+a+fixed+schedule.+A+queue+certificate+is+verified+by+one+head+reading+pops+and+a+second+head+checking+the+two+outputs+per+step.+Both+problems+are+decidable+with+one+head.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Resolves+%C2%A74.2%282%29+with+a+fixed+two-head+reduction+and+one-head+boundary.+Independently+reviewed.+Lean+FIFO+invariant+and+135%2C720+exact+scan+checks.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30060-oblivious-head-decidability-form.md)

### FORM-21936 · Solution: Disprove the zeta-fiber bound in Challenge 2.2

**Points if merged** · 500 (solution)

Disproves Katz's Challenge 2.2 in every fixed genus at least ten by finding Frobenius polynomial fibers of size at least a positive power of the field size in characteristic two.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21936-supersingular-zeta-fibers-reviewed?expand=1&title=%5BFORM-21936%5D+Solution%3A+Disprove+the+zeta-fiber+bound+in+Challenge+2.2&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21936%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21936%2Faghilliotti-supersingular-zeta-fibers.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ADisproves+Katz%27s+Challenge+2.2+in+every+fixed+genus+at+least+ten+by+finding+Frobenius+polynomial+fibers+of+size+at+least+a+positive+power+of+the+field+size+in+characteristic+two.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+proof+combines+the+credited+supersingular+dimension+theorem+with+rational+point+counts+and+normalized+coefficient+bounds.+Run+python3+verify.py+for+a+separate+exact+genus-16+example%2C+certified+from+point+counts+over+the+first+16+extensions+of+F_2.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21936-supersingular-zeta-fibers-form.md)

### FORM-21168 · Solution: Counterexamples on local primitive degrees and irreducible tensors

**Points if merged** · 500 (solution)

[PR #1846](https://github.com/Okidoki9903/unsolved-science/pull/1846) specifies maximum primitive degree Question 4.1. This result settles local-degree Question 4.2 and Conjecture 4.5.

Disproves Yuan, He and You's Question 4.2 and Conjecture 4.5. Primitive order-three tensors have arbitrarily large gaps in their local degree sets, and an irreducible tensor can have a successful singleton and a periodic singleton.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21168-primitive-tensor-counterexamples?expand=1&title=%5BFORM-21168%5D+Solution%3A+Counterexamples+on+local+primitive+degrees+and+irreducible+tensors&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21168%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21168%2Faghilliotti-primitive-tensor-counterexamples.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0ADisproves+Yuan%2C+He+and+You%27s+Question+4.2+and+Conjecture+4.5.+Primitive+order-three+tensors+have+arbitrarily+large+gaps+in+their+local+degree+sets%2C+and+an+irreducible+tensor+can+have+a+successful+singleton+and+a+periodic+singleton.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+manuscript+gives+both+exact+constructions%2C+the+extension+to+arbitrary+order%2C+and+the+classification+of+successful+singleton+counts.+Run+python3+verify.py+from+the+artifact+directory.+Its+README+gives+the+pinned+Lean+command+for+the+parametric+gap+proof+and+the+irreducible+three-dimensional+counterexample.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21168-primitive-tensor-counterexamples-form.md)

### ARXC-30055 · Solution: Determine when paired cycle signs minimize spectral radius

**Points if merged** · 500 (solution)

[PR #750](https://github.com/Okidoki9903/unsolved-science/pull/750) addresses the separate signed spectral radius bound. This contribution answers the paired-cycle question after Proposition 3.27. Separate credit is subject to the whole-ID rule.

Answers the question after Proposition 3.27. On a nine-vertex cactus of equal odd cycles, every opposite-sign pairing has radius above 8/3 while one unpaired signature has radius below 8/3. When all cycles share one vertex, opposite-sign pairing is optimal. A Schur-complement calculation characterizes all minimizing signatures of mixed-length bouquets.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30055-paired-cycle-signings?expand=1&title=%5BARXC-30055%5D+Solution%3A+Determine+when+paired+cycle+signs+minimize+spectral+radius&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30055%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30055%2Faghilliotti-paired-cycle-signings.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+question+after+Proposition+3.27.+On+a+nine-vertex+cactus+of+equal+odd+cycles%2C+every+opposite-sign+pairing+has+radius+above+8%2F3+while+one+unpaired+signature+has+radius+below+8%2F3.+When+all+cycles+share+one+vertex%2C+opposite-sign+pairing+is+optimal.+A+Schur-complement+calculation+characterizes+all+minimizing+signatures+of+mixed-length+bouquets.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Exact+integer+minors+and+Lean+decay+checks.+PR+%23750+addresses+a+different+bound.+Separate+whole-ID+credit+needs+review.%0A%0ARepository+checks+passed.+This+problem+has+no+registered+verifier.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30055-paired-cycle-signings-form.md)

### FORM-21871 · Solution: Classify recurrence of the anisotropic planar walk

**Points if merged** · 500 (solution)

Gives a necessary and sufficient recurrence criterion for the full row-anisotropic planar walk in Question 1 and disproves the suggested converse to the paper's sufficient test.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21871-anisotropic-walk-recurrence-prior-checked?expand=1&title=%5BFORM-21871%5D+Solution%3A+Classify+recurrence+of+the+anisotropic+planar+walk&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21871%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21871%2Faghilliotti-anisotropic-walk-recurrence.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AGives+a+necessary+and+sufficient+recurrence+criterion+for+the+full+row-anisotropic+planar+walk+in+Question+1+and+disproves+the+suggested+converse+to+the+paper%27s+sufficient+test.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+for+exact+finite+cylinder+and+strip+comparisons.+The+proof+applies+to+all+row+probabilities+in+Question+1+and+gives+a+recurrent+logarithmic+example+with+convergence+of+the+earlier+sufficient+series.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21871-anisotropic-walk-recurrence-form.md)

### FORM-20733 · Solution: Disprove the lagged Borel–Cantelli implication for every lag above one

**Points if merged** · 500 (solution)

Disproves the lagged summability implication for every lag at least three and gives an exact criterion by residue class.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20733-lagged-borel-cantelli?expand=1&title=%5BFORM-20733%5D+Solution%3A+Disprove+the+lagged+Borel%E2%80%93Cantelli+implication+for+every+lag+above+one&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20733%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20733%2Faghilliotti-lagged-borel-cantelli.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ADisproves+the+lagged+summability+implication+for+every+lag+at+least+three+and+gives+an+exact+criterion+by+residue+class.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20733%2Fartifacts%2Faghilliotti-lagged-borel-cantelli%2FLaggedSummability.lean%60.+Lean+verifies+measurable+interval+events+with+summable+lag+products+and+both+divergent+marginal+series.+The+exact+question+is+in+the+DOI-linked+abstract.+The+article+body+was+unavailable.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20733-lagged-borel-cantelli-form.md)

### ARXC-30114 · Solution: Resolve the returning nondeterministic reversal question

**Points if merged** · 500 (solution)

Answers the open returning nondeterministic reversal question in Kutrib, Malcher and Wendlandt's Table 1. A five-state returning DFA recognizes a language whose reverse no returning NFA with translucent letters recognizes. Position constraints force an arbitrarily long unary prefix to be read before comparison, which yields a pumping contradiction.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30114-translucent-reversal?expand=1&title=%5BARXC-30114%5D+Solution%3A+Resolve+the+returning+nondeterministic+reversal+question&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30114%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30114%2Faghilliotti-translucent-reversal.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+open+returning+nondeterministic+reversal+question+in+Kutrib%2C+Malcher+and+Wendlandt%27s+Table+1.+A+five-state+returning+DFA+recognizes+a+language+whose+reverse+no+returning+NFA+with+translucent+letters+recognizes.+Position+constraints+force+an+arbitrarily+long+unary+prefix+to+be+read+before+comparison%2C+which+yields+a+pumping+contradiction.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Resolves+Table+1+returning+nondeterministic+reversal.+Independently+reviewed.+Five-state+witness%2C+general+negative+Lean+proof%2C+and+exact+Python+checks.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30114-translucent-reversal-form.md)

### FORM-21046 · Solution: Disprove the two proposed embedding minima

**Points if merged** · 500 (solution)

[PR #1842](https://github.com/Okidoki9903/unsolved-science/pull/1842) specifies the broad residual embedding question. This result refutes the two proposed formulas and proves the stated special optima. The general optimum remains open.

Disproves both proposed Steiner embedding minima in Section 6 and proves exact feasibility thresholds for two and four extra points, plus the exact minimum in two infinite parameter families.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21046-steiner-embedding-minima?expand=1&title=%5BFORM-21046%5D+Solution%3A+Disprove+the+two+proposed+embedding+minima&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21046%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21046%2Faghilliotti-steiner-embedding-minima.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ADisproves+both+proposed+Steiner+embedding+minima+in+Section+6+and+proves+exact+feasibility+thresholds+for+two+and+four+extra+points%2C+plus+the+exact+minimum+in+two+infinite+parameter+families.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+to+check+six+exact+pair-count+certificates.+The+solution+covers+both+printed+guesses%2C+gives+exact+thresholds+at+two+and+four+extra+points%2C+and+computes+the+optimum+in+two+infinite+parameter+families.+The+broader+optimum+outside+these+ranges+remains+open.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21046-steiner-embedding-minima-form.md)

### FORM-21940 · Solution: Decide just touching from invariant digit lattices

**Points if merged** · 500 (solution)

[PR #1860](https://github.com/Okidoki9903/unsolved-science/pull/1860) audits the known scalar digit theorem. This result treats the matrix-class criterion and the coordinatewise-gcd counterexample.

Gives an invariant-subspace test for when a digit system is just touching in the source's matrix class and an elementary diagonal counterexample to sufficiency of coordinatewise gcd one.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21940-invariant-subspaces-for-jtcs-reviewed?expand=1&title=%5BFORM-21940%5D+Solution%3A+Decide+just+touching+from+invariant+digit+lattices&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21940%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21940%2Faghilliotti-invariant-subspaces-for-jtcs.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AGives+an+invariant-subspace+test+for+when+a+digit+system+is+just+touching+in+the+source%27s+matrix+class+and+an+elementary+diagonal+counterexample+to+sufficiency+of+coordinatewise+gcd+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AThe+proof+derives+a+polynomial-bit-time+test+from+Lagarias-Wang.+The+diagonal+counterexample+generates+the+full+grid+and+has+overlap+area+two+with+its+unit+translate.+With+SymPy%2C+run+python3+verify.py+to+compare+against+exact+carry-state+reachability+on+55+digit+systems%2C+including+a+genuinely+two-dimensional+invariant-subspace+obstruction.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21940-invariant-subspaces-for-jtcs-form.md)

### FORM-21190 · Solution: Characterize agreement and properness of belief compositions

**Points if merged** · 500 (solution)

Answers Kratochvíl and Jiroušek’s Open Problems 1 and 2. An overlap-set kernel gives necessary and sufficient input conditions for D/F agreement and for a proper D-composition under the original signed convention.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21190-belief-composition-overlap?expand=1&title=%5BFORM-21190%5D+Solution%3A+Characterize+agreement+and+properness+of+belief+compositions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21190%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21190%2Faghilliotti-belief-composition-overlap.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Kratochv%C3%ADl+and+Jirou%C5%A1ek%E2%80%99s+Open+Problems+1+and+2.+An+overlap-set+kernel+gives+necessary+and+sufficient+input+conditions+for+D%2FF+agreement+and+for+a+proper+D-composition+under+the+original+signed+convention.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21190%2Fartifacts%2Faghilliotti-belief-composition-overlap%2FOverlapKernel.lean%60.+Original+Problems+1%E2%80%932.+Lean+checks+the+overlap+kernel.+Exact+rational+replay+compares+250+instances+with+full+joint-frame+inversion%2C+including+signed+data.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21190-belief-composition-overlap-form.md)

### FORM-21139 · Solution: Narrow both bounds for grid obstruction sets

**Points if merged** · 500 (solution)

Answers Gasarch's Section 3, item 2 request to narrow both bounds on the number of minimal grids with no rectangle-free c-coloring. A cyclic matching schedule gives at least 2 floor(c/2) obstructions. An antichain split and a column pair-count bound give O(c^(61/40)) obstructions for all c, and O(c^(3/2)) when c is a prime power.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21139-grid-obstruction-count-bounds?expand=1&title=%5BFORM-21139%5D+Solution%3A+Narrow+both+bounds+for+grid+obstruction+sets&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21139%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21139%2Faghilliotti-grid-obstruction-count-bounds.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+Gasarch%27s+Section+3%2C+item+2+request+to+narrow+both+bounds+on+the+number+of+minimal+grids+with+no+rectangle-free+c-coloring.+A+cyclic+matching+schedule+gives+at+least+2+floor%28c%2F2%29+obstructions.+An+antichain+split+and+a+column+pair-count+bound+give+O%28c%5E%2861%2F40%29%29+obstructions+for+all+c%2C+and+O%28c%5E%283%2F2%29%29+when+c+is+a+prime+power.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Gasarch+%C2%A73%282%29.+Proves+a+linear+lower+bound+and+subquadratic+upper+bounds.+Independent+audit+cleared+both.+Exact+Python+checks+and+four+Lean+lemmas.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21139-grid-obstruction-count-bounds-form.md)

### FORM-21147 · Solution: Resolve the sensor capacity transition in the Bernoulli model

**Points if merged** · 500 (solution)

Disproves the proposed first-order transition in Murayama and Davis’s ideal Bernoulli model. Under their increasing capacity law the global error infimum occurs as individual rates vanish for every interior noise value. The exact fixed-capacity comparison has a continuous threshold.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21147-sensor-capacity-transition?expand=1&title=%5BFORM-21147%5D+Solution%3A+Resolve+the+sensor+capacity+transition+in+the+Bernoulli+model&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21147%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21147%2Faghilliotti-sensor-capacity-transition.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0ADisproves+the+proposed+first-order+transition+in+Murayama+and+Davis%E2%80%99s+ideal+Bernoulli+model.+Under+their+increasing+capacity+law+the+global+error+infimum+occurs+as+individual+rates+vanish+for+every+interior+noise+value.+The+exact+fixed-capacity+comparison+has+a+continuous+threshold.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21147%2Fartifacts%2Faghilliotti-sensor-capacity-transition%2FSensorExponent.lean%60.+Exact+binomial+bounds+settle+the+dynamic+law+and+the+fixed-capacity+comparison.+Lean+checks+the+weighted+power+estimate+and+the+scaled+exponent+bound.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21147-sensor-capacity-transition-form.md)

### FORM-20629 · Solution: A strongly convex function with no Hessian limit at the origin

**Points if merged** · 500 (solution)

Answers the finite-dimensional second-order existence question after equation (2). An everywhere twice Fréchet differentiable, globally strongly convex function on the real plane has no Hessian limit at the origin.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20629-discontinuous-hessian?expand=1&title=%5BFORM-20629%5D+Solution%3A+A+strongly+convex+function+with+no+Hessian+limit+at+the+origin&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20629%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20629%2Faghilliotti-discontinuous-hessian.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+finite-dimensional+second-order+existence+question+after+equation+%282%29.+An+everywhere+twice+Fr%C3%A9chet+differentiable%2C+globally+strongly+convex+function+on+the+real+plane+has+no+Hessian+limit+at+the+origin.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20629%2Fartifacts%2Faghilliotti-discontinuous-hessian%2FCounterexample.lean%60.+Second-order+question+after+equation+%282%29.+Lean+verifies+twice+Frechet+differentiability%2C+convexity%2C+and+no+Hessian+limit.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20629-discontinuous-hessian-form.md)

### FORM-21202 · Solution: Classify finite groups satisfying the subgroup-exponent bound

**Points if merged** · 500 (solution)

Solves Tărnăuceanu’s Problems 1 and 2. The finite groups meeting the subgroup-exponent bound are exactly the cyclic groups of deficient or perfect order, and this class is closed under subgroups and quotients.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21202-subgroup-exponent-classification?expand=1&title=%5BFORM-21202%5D+Solution%3A+Classify+finite+groups+satisfying+the+subgroup-exponent+bound&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21202%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21202%2Faghilliotti-subgroup-exponent-classification.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0ASolves+T%C4%83rn%C4%83uceanu%E2%80%99s+Problems+1+and+2.+The+finite+groups+meeting+the+subgroup-exponent+bound+are+exactly+the+cyclic+groups+of+deficient+or+perfect+order%2C+and+this+class+is+closed+under+subgroups+and+quotients.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21202%2Fartifacts%2Faghilliotti-subgroup-exponent-classification%2FExponentCount.lean%60.+Lean+verifies+the+classification+and+the+divisor-sum+inequality+used+for+subgroup+and+quotient+closure.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21202-subgroup-exponent-classification-form.md)

### FORM-21022 · Solution: Compute all exact parking-count moments for trees and mappings

**Points if merged** · 500 (solution)

[PR #1841](https://github.com/Okidoki9903/unsolved-science/pull/1841) audits known first-moment counts. This result gives exact recurrences for all raw moments.

Computes every exact raw moment of the parking-function count on a random rooted labelled tree and on a uniformly random mapping, covering the two versions of the higher-moment question in Srakar and Lackner–Panholzer.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21022-exact-parking-moments-source-checked?expand=1&title=%5BFORM-21022%5D+Solution%3A+Compute+all+exact+parking-count+moments+for+trees+and+mappings&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21022%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21022%2Faghilliotti-exact-parking-moments.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AComputes+every+exact+raw+moment+of+the+parking-function+count+on+a+random+rooted+labelled+tree+and+on+a+uniformly+random+mapping%2C+covering+the+two+versions+of+the+higher-moment+question+in+Srakar+and+Lackner%E2%80%93Panholzer.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+in+the+artifact+directory.+It+directly+enumerates+host+trees+and+mappings+and+simulates+ordered+parking+to+reproduce+three+moments+through+n%3D4%2C+and+confirms+the+published+first-moment+identity+through+n%3D5.+The+proof+gives+polynomial-time+exact+finite+moment+recurrences+at+each+fixed+moment+order%2C+with+zero-net+occupancy+enforced+separately+for+each+mapping+component.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21022-exact-parking-moments-form.md)

### FORM-21145 · Solution: Resolve common-channel Gramian and Boltzmann clustering

**Points if merged** · 500 (solution)

Proves that a deterministic common channel maximizes pairwise mutual information for Gramian and Euclidean Boltzmann data. A certified 17-point metric disproves the analogous assertion for arbitrary metrics.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21145-pairwise-clustering-optimality?expand=1&title=%5BFORM-21145%5D+Solution%3A+Resolve+common-channel+Gramian+and+Boltzmann+clustering&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21145%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21145%2Faghilliotti-pairwise-clustering-optimality.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AProves+that+a+deterministic+common+channel+maximizes+pairwise+mutual+information+for+Gramian+and+Euclidean+Boltzmann+data.+A+certified+17-point+metric+disproves+the+analogous+assertion+for+arbitrary+metrics.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify_metric.py%60.+The+rational+check+covers+all+162+hard+assignments.+Lean+verifies+the+binary+curvature+bound.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21145-pairwise-clustering-optimality-form.md)

### FORM-21135 · Solution: Chebyshev polynomials with no compact orthogonality measure in Problem 5.3

**Points if merged** · 500 (solution)

[PR #1842](https://github.com/Okidoki9903/unsolved-science/pull/1842) specifies Markov-exponent Problem 4.4. This result answers Chebyshev orthogonality Problem 5.3.

Answers Problem 5.3 negatively. An explicit coefficient norm has unique monic Chebyshev polynomials in every degree, yet no compactly supported probability measure makes even the positive-degree minimizers pairwise orthogonal.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21135-chebyshev-orthogonality?expand=1&title=%5BFORM-21135%5D+Solution%3A+Chebyshev+polynomials+with+no+compact+orthogonality+measure+in+Problem+5.3&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21135%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21135%2Faghilliotti-chebyshev-orthogonality.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%0A%0A%23%23%23+Summary%0AAnswers+Problem+5.3+negatively.+An+explicit+coefficient+norm+has+unique+monic+Chebyshev+polynomials+in+every+degree%2C+yet+no+compactly+supported+probability+measure+makes+even+the+positive-degree+minimizers+pairwise+orthogonal.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21135%2Fartifacts%2Faghilliotti-chebyshev-orthogonality%2FCounterexample.lean%60.+Lean+checks+the+norm%2C+unique+minimizers%2C+and+failure+of+orthogonality+for+every+compact+probability+measure.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21135-chebyshev-orthogonality-form.md)

### FORM-21948 · Solution: Classify five properties of all paired-color tantrix graphs

**Points if merged** · 500 (solution)

Answers the Eulerian, bipartiteness, planarity, vertex-coloring, and edge-coloring questions for loopless tantrix graphs with two endpoints per color. Treats all numbers of colors, with either rotation or reflection equivalence and either including or deleting all-opposite arrangements. Gives the exact bipartition sizes and proves connectivity.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21948-tantrix-bipartite-eulerian?expand=1&title=%5BFORM-21948%5D+Solution%3A+Classify+five+properties+of+all+paired-color+tantrix+graphs&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21948%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21948%2Faghilliotti-tantrix-bipartite-eulerian.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+Eulerian%2C+bipartiteness%2C+planarity%2C+vertex-coloring%2C+and+edge-coloring+questions+for+loopless+tantrix+graphs+with+two+endpoints+per+color.+Treats+all+numbers+of+colors%2C+with+either+rotation+or+reflection+equivalence+and+either+including+or+deleting+all-opposite+arrangements.+Gives+the+exact+bipartition+sizes+and+proves+connectivity.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+16+graphs+and+308%2C506+directed+adjacency+incidences.+Lean+checks+parity.+The+proof+credits+the+classical+count+and+n%3D3+case.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21948-tantrix-bipartite-eulerian-form.md)

### FORM-21010 · Solution: Solve Ibn al-Khawwām’s sixth problem for rational targets

**Points if merged** · 500 (solution)

[PR #1841](https://github.com/Okidoki9903/unsolved-science/pull/1841) audits Problem 28, a known quartic reduction. This result classifies rational targets in Problem 6.

Solves Ibn al-Khawwām’s sixth problem for every rational target. A cubic denominator test and one integer binary search decide existence and reconstruct the unique unordered pair. The sole integer target is 28, from 1+9.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21010-ibn-al-khawwam-sixth-final?expand=1&title=%5BFORM-21010%5D+Solution%3A+Solve+Ibn+al-Khaww%C4%81m%E2%80%99s+sixth+problem+for+rational+targets&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21010%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21010%2Faghilliotti-ibn-al-khawwam-sixth.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ASolves+Ibn+al-Khaww%C4%81m%E2%80%99s+sixth+problem+for+every+rational+target.+A+cubic+denominator+test+and+one+integer+binary+search+decide+existence+and+reconstruct+the+unique+unordered+pair.+The+sole+integer+target+is+28%2C+from+1%2B9.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+1%2C004+rational+chord+fixtures+and+target+28.+The+proof+credits+the+historical+substitution+and+distinguishes+Problem+11.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21010-ibn-al-khawwam-sixth-form.md)

### FORM-21012 · Solution: Prove the sharp Chatterjea range in generalized Branciari spaces

**Points if merged** · 500 (solution)

[PR #1841](https://github.com/Okidoki9903/unsolved-science/pull/1841) audits the known four-point inequality separation. This result resolves the sharp Chatterjea range in Problem 1.

Solves Kostić’s Problem 1 by proving the Chatterjea fixed point theorem on complete generalized Branciari spaces for every constant below 1/2. The integer shift gives an exact counterexample at 1/2.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21012-sharp-chatterjea-constant?expand=1&title=%5BFORM-21012%5D+Solution%3A+Prove+the+sharp+Chatterjea+range+in+generalized+Branciari+spaces&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21012%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21012%2Faghilliotti-sharp-chatterjea-constant.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ASolves+Kosti%C4%87%E2%80%99s+Problem+1+by+proving+the+Chatterjea+fixed+point+theorem+on+complete+generalized+Branciari+spaces+for+every+constant+below+1%2F2.+The+integer+shift+gives+an+exact+counterexample+at+1%2F2.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21012%2Fartifacts%2Faghilliotti-sharp-chatterjea-constant%2FSharp.lean%60.+Lean+checks+the+endpoint+counterexample+and+absorption+inequality.+The+written+convergence+proof+covers+the+strict+range+and+credits+related+results.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21012-sharp-chatterjea-constant-form.md)

### FORM-20258 · Solution: Disprove universal Dedekind-complete lattice algebra extensions

**Points if merged** · 500 (solution)

[PR #1803](https://github.com/Okidoki9903/unsolved-science/pull/1803) specifies Wickstead’s Problem 2 on regular-operator embeddings. This result disproves the universal extension in Problem 12.

Answers Wickstead’s Problem 12 negatively. Any proposed Dedekind-complete universal extension of the convergent sequences would give two distinct lattice algebra extensions of the ordinary limit map to the real numbers.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20258-no-universal-dedekind-extension?expand=1&title=%5BFORM-20258%5D+Solution%3A+Disprove+universal+Dedekind-complete+lattice+algebra+extensions&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20258%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20258%2Faghilliotti-no-universal-dedekind-extension.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Wickstead%E2%80%99s+Problem+12+negatively.+Any+proposed+Dedekind-complete+universal+extension+of+the+convergent+sequences+would+give+two+distinct+lattice+algebra+extensions+of+the+ordinary+limit+map+to+the+real+numbers.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-20258%2Fartifacts%2Faghilliotti-no-universal-dedekind-extension%2FCompletion.lean%60.+Lean+checks+the+order+constraints+and+two+distinct+limit-map+extensions.+The+written+proof+handles+the+universal+property.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20258-no-universal-dedekind-extension-form.md)

### FORM-20415 · Solution: Prove the tripartite and multipartite line-completion conjectures

**Points if merged** · 500 (solution)

Proves Bagga and Beineke's eight displayed tripartite line-completion formulas and their proposed extensions to any number of parts of the theorems for all-even sizes and for equal odd sizes. The smaller side bounds the common edge count by a balanced Turán number. In the one exceptional tripartite pattern the sharp value is one less.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20415-line-completion-conjectures?expand=1&title=%5BFORM-20415%5D+Solution%3A+Prove+the+tripartite+and+multipartite+line-completion+conjectures&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20415%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20415%2Faghilliotti-multipartite-line-completion.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AProves+Bagga+and+Beineke%27s+eight+displayed+tripartite+line-completion+formulas+and+their+proposed+extensions+to+any+number+of+parts+of+the+theorems+for+all-even+sizes+and+for+equal+odd+sizes.+The+smaller+side+bounds+the+common+edge+count+by+a+balanced+Tur%C3%A1n+number.+In+the+one+exceptional+tripartite+pattern+the+sharp+value+is+one+less.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+214+exact+instances.+Lean+checks+a+scalar+inequality.+The+proof+credits+Conjecture+1+and+the+known+equal-odd+case.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20415-multipartite-line-completion-form.md)

### FORM-20857 · Solution: Solve Question 15 on principal nil evolution algebras

**Points if merged** · 500 (solution)

[PR #1841](https://github.com/Okidoki9903/unsolved-science/pull/1841) specifies the separate tensor non-cancellation question. This result answers principal nilpotence Question 15.

Answers Question 15 for evolution algebras of arbitrary Hamel dimension over every field. Acyclicity characterizes principal nil, and the longest directed path length determines the exact common exponent when bounded. The Hilbert extension corrects the cited counterexample.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20857-principal-nil-evolution-algebras-reviewed?expand=1&title=%5BFORM-20857%5D+Solution%3A+Solve+Question+15+on+principal+nil+evolution+algebras&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20857%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20857%2Faghilliotti-principal-nil-evolution-algebras.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AAnswers+Question+15+for+evolution+algebras+of+arbitrary+Hamel+dimension+over+every+field.+Acyclicity+characterizes+principal+nil%2C+and+the+longest+directed+path+length+determines+the+exact+common+exponent+when+bounded.+The+Hilbert+extension+corrects+the+cited+counterexample.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+20%2C297+weighted+graphs%2C+paths+and+shortcuts.+The+written+proof+treats+arbitrary+dimension+and+corrects+the+cited+Hilbert+preprint.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20857-principal-nil-evolution-algebras-form.md)

### FORM-21205 · Solution: Disprove convexity of fixed-mass vector subrange closures

**Points if merged** · 500 (solution)

Answers Sofi’s Problem 2.23 negatively by constructing a nonatomic vector measure with convex norm closure on every restricted range whose fixed-mass subrange misses the midpoint of two attainable values by positive distance.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21205-nonconvex-vector-subrange?expand=1&title=%5BFORM-21205%5D+Solution%3A+Disprove+convexity+of+fixed-mass+vector+subrange+closures&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21205%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21205%2Faghilliotti-nonconvex-vector-subrange.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Sofi%E2%80%99s+Problem+2.23+negatively+by+constructing+a+nonatomic+vector+measure+with+convex+norm+closure+on+every+restricted+range+whose+fixed-mass+subrange+misses+the+midpoint+of+two+attainable+values+by+positive+distance.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21205%2Fartifacts%2Faghilliotti-nonconvex-vector-subrange%2FFiber.lean%60.+Lean+checks+measure+uniqueness+and+midpoint+separation.+The+written+proof+constructs+the+measure+and+proves+range+convexity.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21205-nonconvex-vector-subrange-form.md)

### FORM-21111 · Solution: Planar polynomial disproves eventual spectral convergence domain inclusion in Problem 2.4

**Points if merged** · 500 (solution)

Answers Berinde–Mărușter–Rus Problem 2.4 negatively. A planar polynomial has a fixed point with strictly decreasing spectral radii of the iterate derivatives, while a point on a two-cycle belongs to every odd convergence domain and to no even one.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21111-spectral-convergence-domains?expand=1&title=%5BFORM-21111%5D+Solution%3A+Planar+polynomial+disproves+eventual+spectral+convergence+domain+inclusion+in+Problem+2.4&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21111%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21111%2Faghilliotti-spectral-convergence-domains.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Berinde%E2%80%93M%C4%83ru%C8%99ter%E2%80%93Rus+Problem+2.4+negatively.+A+planar+polynomial+has+a+fixed+point+with+strictly+decreasing+spectral+radii+of+the+iterate+derivatives%2C+while+a+point+on+a+two-cycle+belongs+to+every+odd+convergence+domain+and+to+no+even+one.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Python+checks+16+exact+odd-even+pairs.+Lean+proves+the+counterexample+for+every+iterate.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21111-spectral-convergence-domains-form.md)

### ARXC-30100 · Solution: Decide cyclic equality for complete length-reducing rewriting systems

**Points if merged** · 500 (solution)

[PR #1335](https://github.com/Okidoki9903/unsolved-science/pull/1335) addresses Problem 43 for asymmetric adjacent swaps. [PR #1347](https://github.com/Okidoki9903/unsolved-science/pull/1347) addresses Problem 42 on commutation. [PR #1436](https://github.com/Okidoki9903/unsolved-science/pull/1436) answers Problem 43 for permutation sweepers. This contribution answers Problem 37. Separate credit under the same catalog ID is subject to the repository’s whole-ID rule.

Answers Kfoury's Open Problem 37 for the finite chains of transpositions in Definition 36. In every finite complete strictly length-reducing system, a path connecting cyclic words can be kept at or below the maximum of the two input lengths and twice the maximum left-side length minus two. Bounded graph connectivity decides the relation.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30100-cyclic-equality-decidable?expand=1&title=%5BARXC-30100%5D+Solution%3A+Decide+cyclic+equality+for+complete+length-reducing+rewriting+systems&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30100%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30100%2Faghilliotti-cyclic-equality-decidable.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+Kfoury%27s+Open+Problem+37+for+the+finite+chains+of+transpositions+in+Definition+36.+In+every+finite+complete+strictly+length-reducing+system%2C+a+path+connecting+cyclic+words+can+be+kept+at+or+below+the+maximum+of+the+two+input+lengths+and+twice+the+maximum+left-side+length+minus+two.+Bounded+graph+connectivity+decides+the+relation.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+58%2C079+words.+Lean+checks+peak+elimination.+PRs+%231335+and+%231347+address+Problems+43+and+42.+Whole-ID+credit+needs+review.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30100-cyclic-equality-decidable-form.md)

### ARXC-30042 · Solution: Problem 17: prove all nine rook-walk diagonal recurrences

**Points if merged** · 500 (solution)

Solves Chen and Kauers’s Problem 17 by proving all nine conjectured rook-diagonal recurrences in dimensions 4–12. A d-dimensional moment transition gives polynomial row certificates, checked against the original Mathematica coefficients in every dimension.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxc-30042-rook-diagonal-recurrences?expand=1&title=%5BARXC-30042%5D+Solution%3A+Problem+17%3A+prove+all+nine+rook-walk+diagonal+recurrences&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXC-30042%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXC-30042%2Faghilliotti-rook-diagonal-recurrences.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+C%2B%2B+prime-field+elimination%0A%0A%23%23%23+Summary%0ASolves+Chen+and+Kauers%E2%80%99s+Problem+17+by+proving+all+nine+conjectured+rook-diagonal+recurrences+in+dimensions+4%E2%80%9312.+A+d-dimensional+moment+transition+gives+polynomial+row+certificates%2C+checked+against+the+original+Mathematica+coefficients+in+every+dimension.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+all+nine+polynomial+identities+and+n%3D0.+The+proof+gives+commands+for+original+Mathematica+comparison+and+prime-field+rank.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXC-30042-rook-diagonal-recurrences-form.md)

### FORM-20457 · Solution: Characterize basic-move connectivity with positive margins

**Points if merged** · 500 (solution)

Answers Yoshida’s structural-zero Problem 4. For each fixed set of positive finite cell capacities, basic moves connect all positive-margin fibers exactly for chordal bipartite allowed-cell graphs. For unbounded cells, padded induced-cycle probes give a finite equivalent condition with sharp total-count cutoff I+J−3.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20457-positive-margin-connectivity-reviewed?expand=1&title=%5BFORM-20457%5D+Solution%3A+Characterize+basic-move+connectivity+with+positive+margins&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20457%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20457%2Faghilliotti-positive-margin-connectivity.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0AAnswers+Yoshida%E2%80%99s+structural-zero+Problem+4.+For+each+fixed+set+of+positive+finite+cell+capacities%2C+basic+moves+connect+all+positive-margin+fibers+exactly+for+chordal+bipartite+allowed-cell+graphs.+For+unbounded+cells%2C+padded+induced-cycle+probes+give+a+finite+equivalent+condition+with+sharp+total-count+cutoff+I%2BJ%E2%88%923.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py+--verify%60.+Checks+4%2C608+patterns+against+exhaustive+fibers.+Lean+checks+padding+and+path+lifting.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20457-positive-margin-connectivity-form.md)

### FORM-20180 · Solution: Classify the MA-group of every cyclic group

**Points if merged** · 500 (solution)

Classifies the MA-group of every finite and infinite cyclic group, answering the first open problem of Shtawzen's paper. It also corrects the printed squarefree formula at order 15.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20180-cyclic-power-map-groups-reviewed?expand=1&title=%5BFORM-20180%5D+Solution%3A+Classify+the+MA-group+of+every+cyclic+group&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20180%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20180%2Faghilliotti-cyclic-power-map-groups.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AClassifies+the+MA-group+of+every+finite+and+infinite+cyclic+group%2C+answering+the+first+open+problem+of+Shtawzen%27s+paper.+It+also+corrects+the+printed+squarefree+formula+at+order+15.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+every+map+through+order+six+and+cyclic+factors+through+order+60.+The+proof+credits+Pettet+and+keeps+the+constant-map+factor.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20180-cyclic-power-map-groups-form.md)

### FORM-21827 · Solution: Determine the sharp heat Chernoff rates for both cusp families

**Points if merged** · 500 (solution)

Determines the exact fixed-time uniform convergence rate of the original heat Chernoff schemes for both cusp families studied by Katalova, Nikbakht and Remizov. It proves a nonconstant phase dependence for the normalized periodic error when lattice aliases dominate.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21827-sharp-heat-chernoff-cusp-rates-reviewed?expand=1&title=%5BFORM-21827%5D+Solution%3A+Determine+the+sharp+heat+Chernoff+rates+for+both+cusp+families&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21827%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21827%2Faghilliotti-sharp-heat-chernoff-cusp-rates.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0ADetermines+the+exact+fixed-time+uniform+convergence+rate+of+the+original+heat+Chernoff+schemes+for+both+cusp+families+studied+by+Katalova%2C+Nikbakht+and+Remizov.+It+proves+a+nonconstant+phase+dependence+for+the+normalized+periodic+error+when+lattice+aliases+dominate.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+moment+defects+and+the+sine-cusp+recurrence.+The+written+proof+credits+smooth-data+estimates+and+proves+the+cusp+rates+and+alias+profile.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21827-sharp-heat-chernoff-cusp-rates-form.md)

### FORM-21238 · Solution: Characterize equality for label-induced chromatic numbers

**Points if merged** · 500 (solution)

Answers Arumugam et al.'s Problems 3.1 and 3.2 with graph-only characterizations for positive edge or vertex labels. The vertex case uses independent-set color counts and the convex hull of their neighborhood differences. The edge case uses alternating color counts on even closed walks. Both total-label equalities hold for every graph.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21238-label-induced-coloring-equalities?expand=1&title=%5BFORM-21238%5D+Solution%3A+Characterize+equality+for+label-induced+chromatic+numbers&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21238%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21238%2Faghilliotti-label-induced-coloring-equalities.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+Arumugam+et+al.%27s+Problems+3.1+and+3.2+with+graph-only+characterizations+for+positive+edge+or+vertex+labels.+The+vertex+case+uses+independent-set+color+counts+and+the+convex+hull+of+their+neighborhood+differences.+The+edge+case+uses+alternating+color+counts+on+even+closed+walks.+Both+total-label+equalities+hold+for+every+graph.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+74+graphs+and+a+Hall+case+on+218+bipartite+graphs.+Lean+verifies+the+walk+identity.+Labels+may+repeat.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21238-label-induced-coloring-equalities-form.md)

### ARXM-30044 · Solution: Construct a right but not left omega-bounded paratopological group

**Points if merged** · 500 (solution)

[PR #1260](https://github.com/Okidoki9903/unsolved-science/pull/1260) addresses Problem 5 only. This contribution answers Problem 10. Separate credit under the same catalog ID is subject to the repository’s whole-ID rule.

Answers Guran’s Problem 10 negatively. An action on a lexicographically ordered union of rational blocks gives a Hausdorff paratopological group that is right omega-bounded and fails left omega-boundedness.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30044-right-omega-narrow?expand=1&title=%5BARXM-30044%5D+Solution%3A+Construct+a+right+but+not+left+omega-bounded+paratopological+group&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30044%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXM-30044%2Faghilliotti-right-omega-narrow.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib%0A%0A%23%23%23+Summary%0AAnswers+Guran%E2%80%99s+Problem+10+negatively.+An+action+on+a+lexicographically+ordered+union+of+rational+blocks+gives+a+Hausdorff+paratopological+group+that+is+right+omega-bounded+and+fails+left+omega-boundedness.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FARXM-30044%2Fartifacts%2Faghilliotti-right-omega-narrow%2FCountableCovers.lean%60.+Lean+checks+topology+and+both+covers.+The+written+proof+gives+the+action+and+Ravsky+mirror.+PR+%231260+addresses+Problem+5.+Whole-ID+credit+needs+review.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30044-right-omega-narrow-form.md)

### FORM-21076 · Solution: Refute both monic-group power subgroup conjectures

**Points if merged** · 500 (solution)

Refutes Conjectures 1 and 2 of Shtawzen (2022) using finite monic groups with m=2 and n=3. Two nonisomorphic groups of order 294 have isomorphic corresponding power subgroups. A group of order 2058 is not metabelian even though both power subgroups are. Lean verifies the groups and the counterexamples. Conjecture 3 follows from the classical Fitting theorem.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21076-monic-group-power-subgroups?expand=1&title=%5BFORM-21076%5D+Solution%3A+Refute+both+monic-group+power+subgroup+conjectures&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21076%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21076%2Faghilliotti-monic-group-power-subgroups.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0ARefutes+Conjectures+1+and+2+of+Shtawzen+%282022%29+using+finite+monic+groups+with+m%3D2+and+n%3D3.+Two+nonisomorphic+groups+of+order+294+have+isomorphic+corresponding+power+subgroups.+A+group+of+order+2058+is+not+metabelian+even+though+both+power+subgroups+are.+Lean+verifies+the+groups+and+the+counterexamples.+Conjecture+3+follows+from+the+classical+Fitting+theorem.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Tests+both+concrete+counterexamples.+Lean+checks+the+finite+models.+The+proof+credits+Fitting%E2%80%99s+theorem+for+Conjecture+3.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21076-monic-group-power-subgroups-form.md)

### FORM-21194 · Solution: Determine the bounded-height rectangular island maximum

**Points if merged** · 500 (solution)

[PR #1846](https://github.com/Okidoki9903/unsolved-science/pull/1846) audits a proved rooted-tree counting lemma. This result gives a bounded-height rectangular-island transfer formula.

Gives an exact transfer formula for the maximum bounded-height rectangular island count at all dimensions and heights. Finite certificates give explicit formulas for every length with four or five rows at height three.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21194-bounded-height-rectangular-islands?expand=1&title=%5BFORM-21194%5D+Solution%3A+Determine+the+bounded-height+rectangular+island+maximum&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21194%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21194%2Faghilliotti-bounded-height-rectangular-islands.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%0A%0A%23%23%23+Summary%0AGives+an+exact+transfer+formula+for+the+maximum+bounded-height+rectangular+island+count+at+all+dimensions+and+heights.+Finite+certificates+give+explicit+formulas+for+every+length+with+four+or+five+rows+at+height+three.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+transfer.py+--verify%60.+Checks+two+height-three+formulas+and+small+exhaustive+counts.+The+transfer+formula+applies+to+every+grid+and+height.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21194-bounded-height-rectangular-islands-form.md)

### FORM-21801 · Solution: Resolve the planar Nelder–Mead convexity-relaxation question

**Points if merged** · 500 (solution)

Resolves the planar convexity-relaxation question in Galántai's Section 7: both Nelder–Mead variants have equal limiting vertex values on every bounded-below upper-semicontinuous quasiconvex objective. A lower-semicontinuous quasiconvex objective with perpetual shrink gives unequal limits.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21801-planar-quasiconvex-nelder-mead-reviewed?expand=1&title=%5BFORM-21801%5D+Solution%3A+Resolve+the+planar+Nelder%E2%80%93Mead+convexity-relaxation+question&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21801%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21801%2Faghilliotti-planar-quasiconvex-nelder-mead.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AResolves+the+planar+convexity-relaxation+question+in+Gal%C3%A1ntai%27s+Section+7%3A+both+Nelder%E2%80%93Mead+variants+have+equal+limiting+vertex+values+on+every+bounded-below+upper-semicontinuous+quasiconvex+objective.+A+lower-semicontinuous+quasiconvex+objective+with+perpetual+shrink+gives+unequal+limits.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+the+reflection+group+and+counterexample.+The+written+proof+extends+Gal%C3%A1ntai%E2%80%99s+prior+analysis+and+requires+review.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21801-planar-quasiconvex-nelder-mead-form.md)

### FORM-21120 · Solution: Prove sharp complement bounds for twelve matching parameters

**Points if merged** · 500 (solution)

[PR #1842](https://github.com/Okidoki9903/unsolved-science/pull/1842) audits the known connected-matching identity. This result gives sharp graph-complement bounds.

Answers the survey's §6 Nordhaus–Gaddum question with sharp lower and upper bounds on the sum and product of all twelve defined maximum P-matching parameters of a graph and its complement. The proof gives extremal constructions for every order and covers the irredundant, neighborhood, and six classical matching variants.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21120-sharp-matching-complement-bounds?expand=1&title=%5BFORM-21120%5D+Solution%3A+Prove+sharp+complement+bounds+for+twelve+matching+parameters&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21120%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21120%2Faghilliotti-sharp-matching-complement-bounds.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+survey%27s+%C2%A76+Nordhaus%E2%80%93Gaddum+question+with+sharp+lower+and+upper+bounds+on+the+sum+and+product+of+all+twelve+defined+maximum+P-matching+parameters+of+a+graph+and+its+complement.+The+proof+gives+extremal+constructions+for+every+order+and+covers+the+irredundant%2C+neighborhood%2C+and+six+classical+matching+variants.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+1%2C100+small+graphs+and+extremal+examples+through+order+60.+Lean+checks+the+private-witness+count.+The+general+proof+is+written.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21120-sharp-matching-complement-bounds-form.md)

### FORM-20339 · Solution: Determine the maximum line concurrence in a tangential polygon

**Points if merged** · 500 (solution)

Solves Smarandache's Open Problem 2.2 for convex circumscribed n-gons. The maximum number of concurrent distinct diagonals and allowed contact chords is n for even n and n−2 for odd n. A projective normalization gives the upper bound, and rational contact sets attain it at every order n≥4.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-20339-tangential-concurrence?expand=1&title=%5BFORM-20339%5D+Solution%3A+Determine+the+maximum+line+concurrence+in+a+tangential+polygon&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-20339%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-20339%2Faghilliotti-tangential-concurrence.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Python+exact%0A%0A%23%23%23+Summary%0ASolves+Smarandache%27s+Open+Problem+2.2+for+convex+circumscribed+n-gons.+The+maximum+number+of+concurrent+distinct+diagonals+and+allowed+contact+chords+is+n+for+even+n+and+n%E2%88%922+for+odd+n.+A+projective+normalization+gives+the+upper+bound%2C+and+rational+contact+sets+attain+it+at+every+order+n%E2%89%A54.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Checks+exact+rational+witnesses.+Lean+verifies+incidence+identities+and+pairing+bounds.+The+written+proof+supplies+the+geometric+bridge.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-20339-tangential-concurrence-form.md)

### FORM-21039 · Solution: Solve Sendra’s characteristic-height cardinality question

**Points if merged** · 500 (solution)

Gives an exact formula for the number of upper Hessenberg Toeplitz Bohemian matrices at every characteristic height and order, answering the cardinality question in Sendra's Sections 5 and 7. It also determines the sharp order threshold for stabilization of the cumulative count at each height at least six.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21039-exact-height-cardinalities?expand=1&title=%5BFORM-21039%5D+Solution%3A+Solve+Sendra%E2%80%99s+characteristic-height+cardinality+question&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21039%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21039%2Faghilliotti-exact-height-cardinalities.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AGives+an+exact+formula+for+the+number+of+upper+Hessenberg+Toeplitz+Bohemian+matrices+at+every+characteristic+height+and+order%2C+answering+the+cardinality+question+in+Sendra%27s+Sections+5+and+7.+It+also+determines+the+sharp+order+threshold+for+stabilization+of+the+cumulative+count+at+each+height+at+least+six.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py+--verify-to+7%60.+Checks+6%2C558+matrices+under+both+signs.+The+written+proof+covers+all+heights+and+orders+and+requires+review.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21039-exact-height-cardinalities-form.md)

## Fork verification pending

### FORM-21125 · Solution: Exact Gabriel circle range counting with linear storage

**Points if merged** · 500 (solution)

**Fork verification is pending.** [Submission checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46384807778) · [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46384813910).

Solves the stated sub-n^(1/2+epsilon) Gabriel circle range-counting target. The exact union count takes O(sqrt n) query time with high probability, linear storage and O(n log n) expected preprocessing. A deterministic option also meets the target.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21125-gabriel-union-counting?expand=1&title=%5BFORM-21125%5D+Solution%3A+Exact+Gabriel+circle+range+counting+with+linear+storage&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21125%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21125%2Faghilliotti-gabriel-union-counting.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%2C+Python+3%0A%0A%23%23%23+Summary%0ASolves+the+stated+sub-n%5E%281%2F2%2Bepsilon%29+Gabriel+circle+range-counting+target.+The+exact+union+count+takes+O%28sqrt+n%29+query+time+with+high+probability%2C+linear+storage+and+O%28n+log+n%29+expected+preprocessing.+A+deterministic+option+also+meets+the+target.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21125%2Fartifacts%2Faghilliotti-gabriel-union-counting%2FGabrielCounting.lean%60.+Gabriel+Circle+Range+Counting%2C+printed+p.+153.+PROOF.md+proves+the+exact+reduction+and+time+bounds.+Lean+checks+the+central+counting+identities.+Run+check_formula.py+in+the+artifact+folder+for+the+exact+replay.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21125-gabriel-union-counting-form.md)

### ARXM-30096 · Solution: Solve Problem 11.5 on the two-color centerpole number of F2

**Points if merged** · 500 (solution)

[PR #788](https://github.com/Okidoki9903/unsolved-science/pull/788) answers finite-group Question 7.7. This result determines the free-group centerpole number in Problem 11.5. Separate credit is subject to the whole-ID rule.

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46384325183).

Answers Banakh’s Problem 11.5: the two-color centerpole number of the rank-two free group is four. The centers 1, a, b and ab force arbitrarily distant odd closed reflection walks. For any three centers, a rank-two core graph involution bounds the vertices of all simple odd reflection cycles, giving a two-coloring outside a finite set.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/arxm-30096-free-group-centerpoles?expand=1&title=%5BARXM-30096%5D+Solution%3A+Solve+Problem+11.5+on+the+two-color+centerpole+number+of+F2&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+ARXM-30096%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FARXM-30096%2Faghilliotti-free-group-centerpoles.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Python+exact%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+Banakh%E2%80%99s+Problem+11.5%3A+the+two-color+centerpole+number+of+the+rank-two+free+group+is+four.+The+centers+1%2C+a%2C+b+and+ab+force+arbitrarily+distant+odd+closed+reflection+walks.+For+any+three+centers%2C+a+rank-two+core+graph+involution+bounds+the+vertices+of+all+simple+odd+reflection+cycles%2C+giving+a+two-coloring+outside+a+finite+set.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+artifact+directory+run+%60python3+verify.py%60.+Problem+11.5.+Both+bounds+independently+reviewed.+Lean+checks+reflection+identities.+Python+replays+100+paths+and+139%2C776+odd+words.%0A%0AOpen+%23788+%280b8ab9a5ee4956826953825c4f73b82b7f75a71a%29+covers+Question+7.7+on+finite+groups.+Separate+credit+requires+maintainer+review.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](ARXM-30096-free-group-centerpoles-form.md)

### FORM-21810 · Solution: Finite total mass characterizes measure-valued diffraction classes

**Points if merged** · 500 (solution)

[PR #1858](https://github.com/Okidoki9903/unsolved-science/pull/1858) specifies Conjecture 4.1. This result answers the Section 3 question on Radon realizations of phase processes.

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46384216647).

Answers the measure-valuedness question restated in Terauds's Section 3. All phase processes admit almost-sure Radon realizations exactly when the total pure-point diffraction mass is finite.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21810-diffraction-finite-mass?expand=1&title=%5BFORM-21810%5D+Solution%3A+Finite+total+mass+characterizes+measure-valued+diffraction+classes&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21810%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21810%2Faghilliotti-diffraction-finite-mass.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%0A%0A%23%23%23+Summary%0AAnswers+the+measure-valuedness+question+restated+in+Terauds%27s+Section+3.+All+phase+processes+admit+almost-sure+Radon+realizations+exactly+when+the+total+pure-point+diffraction+mass+is+finite.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21810%2Fartifacts%2Faghilliotti-diffraction-finite-mass%2FSmoothedMoments.lean%60.+See+proof.md+for+the+full+criterion+and+the+geometric+counterexample+to+Theorem+3.4.+SmoothedMoments.lean+checks+the+moment+inequalities+and+exact+sums.+The+source+claim+concerns+almost-sure+sample+Radon+representations.+PR+%231858+concerns+the+separate+autocorrelation+continuity+conjecture.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21810-diffraction-finite-mass-form.md)

### FORM-21537 · Solution: An induced obstruction for every bar visibility parameter

**Points if merged** · 500 (solution)

[PR #1850](https://github.com/Okidoki9903/unsolved-science/pull/1850) specifies point-visibility coloring Open Problem 4. This result answers bar-visibility Open Problem 20 and the two originating induced-obstruction questions.

**Fork verification is pending.** [Lean checks](https://github.com/aghilliotti/unsolved-science/actions/runs/46384082969).

Answers Ghosh–Goswami Open Problem 20 and both induced-obstruction questions of Hartke–Vandenbussche–Wenger. A five-cycle joined to 12,601 independent vertices is forbidden as an induced subgraph for every bar visibility parameter, though all its triangle-free induced subgraphs are planar.

**[Open prefilled GitHub PR form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21537-forbidden-bar-visibility?expand=1&title=%5BFORM-21537%5D+Solution%3A+An+induced+obstruction+for+every+bar+visibility+parameter&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21537%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21537%2Faghilliotti-forbidden-bar-visibility.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol+%28medium%29%2C+Lean+4.36%2C+Mathlib+4.36.0%0A%0A%23%23%23+Summary%0AAnswers+Ghosh%E2%80%93Goswami+Open+Problem+20+and+both+induced-obstruction+questions+of+Hartke%E2%80%93Vandenbussche%E2%80%93Wenger.+A+five-cycle+joined+to+12%2C601+independent+vertices+is+forbidden+as+an+induced+subgraph+for+every+bar+visibility+parameter%2C+though+all+its+triangle-free+induced+subgraphs+are+planar.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0AFrom+the+repo+root+run+%60python3+tools%2Flean_check.py+--require-compile+submissions%2Fsolutions%2FFORM-21537%2Fartifacts%2Faghilliotti-forbidden-bar-visibility%2FIntervalNesting.lean%60.+PR+%231850+addresses+point-visibility+Q4.+See+proof.md+for+the+geometry+and+exact+Lean+command.+Lean+checks+interval+nesting.+Showcase+feed+regenerated.+Showcase+feed+regenerated.%0A%0ACredited+contributor+%40aghilliotti.%0A)** · [Short form and copyable description](FORM-21537-forbidden-bar-visibility-form.md)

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
