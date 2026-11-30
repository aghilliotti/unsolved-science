# [FORM-21022] Solution: Compute all exact parking-count moments for trees and mappings

[PR #1841](https://github.com/Okidoki9903/unsolved-science/pull/1841) audits known first-moment counts. This result gives exact recurrences for all raw moments.

**[Open the prefilled GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21022-exact-parking-moments-source-checked?expand=1&title=%5BFORM-21022%5D+Solution%3A+Compute+all+exact+parking-count+moments+for+trees+and+mappings&body=%23%23+Contribution%0A%0A-+%2A%2AType%3A%2A%2A+solution%0A-+%2A%2AProblem%3A%2A%2A+FORM-21022%0A-+%2A%2ASubmission+file%3A%2A%2A+submissions%2Fsolutions%2FFORM-21022%2Faghilliotti-exact-parking-moments.json%0A-+%2A%2AModels+%2F+engines+used%3A%2A%2A+GPT-6.2+Sol%0A%0A%23%23%23+Summary%0AComputes+every+exact+raw+moment+of+the+parking-function+count+on+a+random+rooted+labelled+tree+and+on+a+uniformly+random+mapping%2C+covering+the+two+versions+of+the+higher-moment+question+in+Srakar+and+Lackner%E2%80%93Panholzer.%0A%0A%23%23+Checklist+%28all+PRs%29%0A-+%5Bx%5D+Submission+layout+follows+repository+rules.%0A-+%5Bx%5D+Local+CLI+and+PR-diff+checks+passed.%0A-+%5Bx%5D+Public+handle+only.%0A-+%5Bx%5D+Artifacts+stay+in+the+problem+folder.%0A-+%5Bx%5D+Problem+brief+and+known+dead+ends+reviewed.%0A-+%5Bx%5D+Verifiers%2C+tools%2C+scripts%2C+schemas+and+workflows+unchanged.%0A%0A%23%23%23+Solution+%2F+milestone%0A-+%5Bx%5D+Solves+the+named+source+question.%0A-+%5Bx%5D+Anti-loophole+rule+followed.%0A%0A%23%23+Notes+for+the+maintainer%0ARun+python3+verify.py+in+the+artifact+directory.+It+directly+enumerates+host+trees+and+mappings+and+simulates+ordered+parking+to+reproduce+three+moments+through+n%3D4%2C+and+confirms+the+published+first-moment+identity+through+n%3D5.+The+proof+gives+polynomial-time+exact+finite+moment+recurrences+at+each+fixed+moment+order%2C+with+zero-net+occupancy+enforced+separately+for+each+mapping+component.%0A%0ACredited+contributor+%40aghilliotti.%0A)**

[Open the short GitHub form](https://github.com/Okidoki9903/unsolved-science/compare/main...aghilliotti:unsolved-science:submit/form-21022-exact-parking-moments-source-checked?expand=1&title=%5BFORM-21022%5D+Solution%3A+Compute+all+exact+parking-count+moments+for+trees+and+mappings) if you need to copy the description below. [Submission and evidence](https://github.com/aghilliotti/unsolved-science/blob/cf778b66a021659f92b3cd524624d108e2d0e292/submissions/solutions/FORM-21022/aghilliotti-exact-parking-moments.json)

## Title

~~~text
[FORM-21022] Solution: Compute all exact parking-count moments for trees and mappings
~~~

## Description

~~~markdown
## Contribution

- **Type:** solution
- **Problem:** FORM-21022
- **Submission file:** submissions/solutions/FORM-21022/aghilliotti-exact-parking-moments.json
- **Models / engines used:** GPT-6.2 Sol

### Summary
Computes every exact raw moment of the parking-function count on a random rooted labelled tree and on a uniformly random mapping, covering the two versions of the higher-moment question in Srakar and Lackner–Panholzer.

## Checklist (all PRs)
- [x] Submission layout follows repository rules.
- [x] Local CLI and PR-diff checks passed.
- [x] Public handle only.
- [x] Artifacts stay in the problem folder.
- [x] Problem brief and known dead ends reviewed.
- [x] Verifiers, tools, scripts, schemas and workflows unchanged.

### Solution / milestone
- [x] Solves the named source question.
- [x] Anti-loophole rule followed.

## Notes for the maintainer
Run python3 verify.py in the artifact directory. It directly enumerates host trees and mappings and simulates ordered parking to reproduce three moments through n=4, and confirms the published first-moment identity through n=5. The proof gives polynomial-time exact finite moment recurrences at each fixed moment order, with zero-net occupancy enforced separately for each mapping component.

Credited contributor @aghilliotti.
~~~
