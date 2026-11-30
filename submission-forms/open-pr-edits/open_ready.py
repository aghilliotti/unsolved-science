#!/usr/bin/env python3
"""Review or open the prepared Unsolved Science PRs with your GitHub CLI account."""
import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import json
import re
import subprocess
import sys
from urllib.parse import parse_qs, quote, urlencode, urlsplit

UPSTREAM = "Okidoki9903/unsolved-science"
FORK = "aghilliotti/unsolved-science"
OWNER = "aghilliotti"
BASE = "b85742e2961a36d117d7f582c92b353e4e8127ad"
FORMS = "47f0863c0298b61854de6bd0ee94da0bf3b67f49"
NEXT_FORMS = "a7b0aa0b56a7ba85feba017f7e087a544f9abbed"
FEED = "web/data/verified.json"

@dataclass(frozen=True)
class Submission:
    pid: str
    slug: str
    head: str
    artifacts: tuple
    branch_override: str = ""
    includes_feed: bool = True
    forms_revision: str = FORMS

    @property
    def branch(self):
        return self.branch_override or f"submit/{self.pid.lower()}-{self.slug}"

    @property
    def form(self):
        return f"submission-forms/{self.pid}-{self.slug}-form.md"

    @property
    def record(self):
        return f"submissions/solutions/{self.pid}/{OWNER}-{self.slug}.json"

    @property
    def files(self):
        directory = f"submissions/solutions/{self.pid}/artifacts/{OWNER}-{self.slug}"
        files = {self.record: "added", **{f"{directory}/{name}": "added" for name in self.artifacts}}
        if self.includes_feed:
            files[FEED] = "modified"
        return files


READY = (
    Submission("ARXM-30037", "ffs3-indecomposable",
               "20054c072d0b1fc58d45972dc6b64d5dc3957674",
               ("Certificate.lean", "proof.md", "verify.py")),
    Submission("FORM-20408", "torus-prime-gap",
               "e10371755639638d09f1c1d637d5b498444ec5c2",
               ("SOLUTION.md", "Spectrum.lean", "Verification.txt", "verify_spectrum.py")),
    Submission("ARXC-30050", "p-gadget-minima",
               "8ace6dc57e48a949d084d4ccaa7f1aeb56522993",
               ("BipartiteCompression.lean", "PortVertexBound.lean",
                "PrintedFourPortException.lean", "proof.md")),
    Submission("FORM-20656", "infinite-packing-spectrum",
               "2af9a83fff96c887fd6f4a08069fccf311d3102d",
               ("PackingSpectrum.lean", "proof.txt")),
    Submission("FORM-20756", "dirichlet-sharp-constant",
               "e46c340248726cfd227780b605025de2ffead4ac",
               ("Counterexample.lean", "Lean-check.txt", "SOLUTION.md")),
    Submission("FORM-21183", "fermat-conjectures-21-24",
               "df1954141579f9df89bd7e83e72392507baf13bd",
               ("Lean-check.txt", "SOLUTION.md", "ShiftedFermat.lean"),
               "submit/form-21183-classify-fermat-conjectures"),
    Submission("FORM-20436", "local-multiset-dimension-bicyclic",
               "72ec20b429ce09bc950a21767434cea7ac840573",
               ("PROOF.md", "PairCollision.lean", "audit_pair_test.py", "verify.py"),
               includes_feed=False),
    Submission("FORM-21192", "chorded-odd-cycle-peg-solitaire",
               "fbc77ab5bb11f519688274bb3d2db7d8d7e5623d",
               ("ExactSearch.lean", "PROOF.md", "meet.cpp", "verify.py"),
               includes_feed=False),
    Submission("FORM-21178", "p4-l-nesting",
               "f65c0b35d60944a4da03c9fe1b6f2a87e1cb4d96",
               ("P4Nesting.lean", "blocks.json", "proof.txt", "verification.csv", "verify.py")),
    Submission('FORM-21039', 'exact-height-cardinalities',
               '4b554526e9584255457f3b5b72f1fff36cda1516', ('SOLUTION.md', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission('FORM-20339', 'tangential-concurrence',
               '292c65dc1b844f6ed167809cc4652029f92666df', ('Concurrence.lean', 'proof.md', 'verify.py'),
               forms_revision=NEXT_FORMS),
    Submission('FORM-21120', 'sharp-matching-complement-bounds',
               '0496532636245d8def722ff642b0c31fa8125ffe', ('PROOF.md', 'WitnessCounts.lean', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission('FORM-21801', 'planar-quasiconvex-nelder-mead',
               'f98a0d46c2d3cb22396788c795009235499e564d', ('SOLUTION.md', 'verify.py'),
               branch_override='submit/form-21801-planar-quasiconvex-nelder-mead-reviewed', includes_feed=False, forms_revision=NEXT_FORMS),
    Submission('FORM-21194', 'bounded-height-rectangular-islands',
               '720902b797e9b40ca23f230f2f7d2af058b8f917', ('SOLUTION.md', 'transfer.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission('FORM-21076', 'monic-group-power-subgroups',
               'f05fafe74b192ca9eab368551b8274ba273fe12c', ('Lean-check.txt', 'Model.lean', 'SOLUTION.md', 'verify.py'),
               forms_revision=NEXT_FORMS),
    Submission('ARXM-30044', 'right-omega-narrow',
               'f2a19fa3befccba5a89ee7c1004f419425cfe7aa', ('CountableCovers.lean', 'SOLUTION.md'),
               forms_revision=NEXT_FORMS),
    Submission('FORM-21238', 'label-induced-coloring-equalities',
               '960f9ce0f1a159137ee4d63588bf26ea85c09bc5', ('ColoringIdentities.lean', 'PROOF.md', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission('FORM-21827', 'sharp-heat-chernoff-cusp-rates',
               'e25ec649a42a09ecc4159e0768aff3ed97f69168', ('SOLUTION.md', 'verify.py'),
               branch_override='submit/form-21827-sharp-heat-chernoff-cusp-rates-reviewed',
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission('FORM-20180', 'cyclic-power-map-groups',
               '42d36b69c84a3fd1fb086ef3c793546b15c67c6d', ('SOLUTION.md', 'verify.py'),
               branch_override='submit/form-20180-cyclic-power-map-groups-reviewed',
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission('FORM-20457', 'positive-margin-connectivity',
               'c47199c7d01eb74412246a355230b9260ce15245', ('Lean-check.txt', 'Padding.lean', 'SOLUTION.md', 'verify.py'),
               branch_override='submit/form-20457-positive-margin-connectivity-reviewed',
               includes_feed=True, forms_revision=NEXT_FORMS),
    Submission("ARXC-30042", "rook-diagonal-recurrences",
               "11d0389bfa712680aa4554280fcdb80b83fc98cc",
               ("compare_source.py", "proof.md", "rank.cpp", "rank_input.py",
                "reconstruct.py", "rook-10.json", "rook-11.json", "rook-12.json",
                "rook-4.json", "rook-5.json", "rook-6.json", "rook-7.json",
                "rook-8.json", "rook-9.json", "source-sha256.txt", "verify.py"),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("ARXC-30100", "cyclic-equality-decidable",
               "a29316b6049de8ae9ceb2165977d14957409cba2",
               ("BoundedPaths.lean", "SOLUTION.md", "verify.py"),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21111", "spectral-convergence-domains",
               "55583f33d06e0dfd70b382b8f30eced0e39322c6", ('Counterexample.lean', 'SOLUTION.md', 'verify.py'),
               includes_feed=True, forms_revision=NEXT_FORMS),
    Submission("FORM-21205", "nonconvex-vector-subrange",
               "895e51f179a2177cb0c8268adb3b3cc8851df672", ('Fiber.lean', 'SOLUTION.md'),
               includes_feed=True, forms_revision=NEXT_FORMS),
    Submission("FORM-20857", "principal-nil-evolution-algebras",
               "db9bc174165dc3243ed3c9f9e698f980b64da293", ('SOLUTION.md', 'verify.py'),
               branch_override="submit/form-20857-principal-nil-evolution-algebras-reviewed",
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-20415", "multipartite-line-completion",
               "989df5b9c4f4e37ca466f513866bee96e98403d6", ('Completion.lean', 'SOLUTION.md', 'verify.py'),
               branch_override="submit/form-20415-line-completion-conjectures",
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-20258", "no-universal-dedekind-extension",
               "0e142ca12730319cb8df7ce42b3836f893d1a117", ('Completion.lean', 'SOLUTION.md'),
               includes_feed=True, forms_revision=NEXT_FORMS),
    Submission("FORM-21012", "sharp-chatterjea-constant",
               "cd5408380aa4d0c4594b5508273caa2cd0b26314", ('SOLUTION.md', 'Sharp.lean'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21010", "ibn-al-khawwam-sixth",
               "ef91e32e8015abe97e674b6d70d42916f04757d6", ('SOLUTION.md', 'verify.py'),
               branch_override="submit/form-21010-ibn-al-khawwam-sixth-final",
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21948", "tantrix-bipartite-eulerian",
               "c2cd3fa72054f248861abf48928962a0b36c65ea", ('CrossingParity.lean', 'SOLUTION.md', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21135", "chebyshev-orthogonality",
               "68eb000162b1e146a8a8e705dde9d4fc960c9a56", ('Counterexample.lean', 'SOLUTION.md'),
               includes_feed=True, forms_revision=NEXT_FORMS),
    Submission("FORM-21145", "pairwise-clustering-optimality",
               "755d334ce550e150c233f147b4e1766e11eabc69", ('BinaryHessian.lean', 'independent_check.py', 'proof.md', 'verify_metric.py'),
               includes_feed=True, forms_revision=NEXT_FORMS),
    Submission("FORM-21022", "exact-parking-moments",
               "cf778b66a021659f92b3cd524624d108e2d0e292", ('SOLUTION.md', 'verify.py'),
               branch_override='submit/form-21022-exact-parking-moments-source-checked', includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21202", "subgroup-exponent-classification",
               "11e57532079cf3cdb72dc03cc041c9da868b26f2", ('ExponentCount.lean', 'SOLUTION.md'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-20629", "discontinuous-hessian",
               "d93ecf0fc2f0c1db9d7ab4bf665f1ab7f28a32ec", ('Counterexample.lean', 'SOLUTION.md'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21147", "sensor-capacity-transition",
               "ace3d15244f4edf489752ec556fecc96387509f9", ('SensorExponent.lean', 'proof.md'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21940", "invariant-subspaces-for-jtcs",
               "803042bd44f27c23386de644acdbfd5cfcf5767f", ('SOLUTION.md', 'verify.py'),
               branch_override='submit/form-21940-invariant-subspaces-for-jtcs-reviewed', includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21139", "grid-obstruction-count-bounds",
               "8212b3437a37b93ec93596116619e0a2d28b9463", ('SOLUTION.md', 'ThresholdGap.lean', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21190", "belief-composition-overlap",
               "21a2e66927656d334a897848eaf8b84c8479264f", ('OverlapKernel.lean', 'check.py', 'proof.md'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21046", "steiner-embedding-minima",
               "da28f87d20e2dad309bf7d499d04a29dfb1f4bb4", ('SOLUTION.md', 'patch11.txt', 'patch5.txt', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("ARXC-30114", "translucent-reversal",
               "a22e8a359ef35db3085ed5aa01d72347761142a6", ('Reversal.lean', 'SOLUTION.md', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-20733", "lagged-borel-cantelli",
               "26c462b0b40b7d34622e9dccbd0b51d56220176a", ('LaggedSummability.lean', 'SOLUTION.md'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21871", "anisotropic-walk-recurrence",
               "fe3bafeddf103cc2d8b49f544228e8d3f3a1717a", ('SOLUTION.md', 'verify.py'),
               branch_override='submit/form-21871-anisotropic-walk-recurrence-prior-checked', includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("ARXC-30055", "paired-cycle-signings",
               "b02ee5d0e0e8db4def6a11d9d76f9eaa2f24d60f", ('PathDecay.lean', 'SOLUTION.md', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21168", "primitive-tensor-counterexamples",
               "b253fa78cbcf37d4e293c9943dc262655775041b", ('PrimitiveTensor.lean', 'README.md', 'proof.md', 'verify.py'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21936", "supersingular-zeta-fibers",
               "2a013cf5c5e32068055c20886d1c0639c0676626", ('SOLUTION.md', 'verify.py'),
               branch_override='submit/form-21936-supersingular-zeta-fibers-reviewed', includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("ARXC-30060", "oblivious-head-decidability",
               "973a75d5263e39b2a65254ad3f609429d9d0f422", ('Certificate.lean', 'SOLUTION.md', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21075", "mh-group-small-orders",
               "9c7c15471406ec4c057ea6aeb7a7cfe69e41f3ed", ('MHGame.lean', 'PROOF.md', 'census.cpp', 'census.txt', 'verify.py'),
               branch_override='submit/form-21075-mh-group-small-orders-reviewed', forms_revision=NEXT_FORMS),
    Submission("FORM-21707", "additive-normality-counterexample",
               "d682c785e000eac0d15cdf3249be0b9a459edece", ('SOLUTION.md',),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21941", "countable-cantor-sum-intervals",
               "c694e81dab80f04a305d77863782f5fcd3735b21", ('GeometricPartition.lean', 'SOLUTION.md'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21731", "incompatible-geometric-convergence",
               "581eb36adf130cabdfb530d7f485f10809115936", ('SOLUTION.md',),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-20322", "laurent-truncation-crossings",
               "d7b2e1f306c0ea6e76b4022fc972b84326281fb8", ('PROOF.md', 'Truncation.lean'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21786", "symmetric-palintiple-carries",
               "249bdd0fb6847497d5fd05a77a20bf7b8fbf18d4", ('SOLUTION.md', 'SymmetricCarries.lean'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21599", "inclusive-variety-closure",
               "7ce4f11636ae09517450b24e6eb57bf8a7a4ba1c", ('SOLUTION.md',),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-20701", "even-cycle-book-labels",
               "56d5f615c5085b134413fd44dc556e4c287e2f52", ('EvenBooks.lean', 'PROOF.md', 'verify.py'),
               forms_revision=NEXT_FORMS),
    Submission("ARXC-30147", "metric-chromatic-inapproximability",
               "fffd45c8f7bfd7aadf0d78584c26c102c04d17ed", ('Bounds.lean', 'SOLUTION.md', 'verify.py'),
               branch_override='submit/arxc-30147-chromatic-hardness', includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21844", "hausdorff-root-exponential",
               "d53d064544c93ac603d9d9477988ad2c2e7e306e", ('SOLUTION.md', 'verify.py'),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-21935", "positive-weight-orbital-stability",
               "7aec4761b258b3f4336e02dec0551b60ca7b46e5", ('OrbitalStability.lean', 'SOLUTION.md'),
               forms_revision=NEXT_FORMS),
    Submission("FORM-21841", "kobayashi-flat-boundary",
               "c90ae3f9d33ae77052e4c25870ca3c14a1bb08a4", ('SOLUTION.md',),
               includes_feed=False, forms_revision=NEXT_FORMS),
    Submission("FORM-20500", "analytic-universal-dimension",
               "51a7e6d8de811d54c85b9f7dd254f73c813c8a2b", ('PROOF.md', 'Universal.lean'),
               forms_revision=NEXT_FORMS),
)

# Reviewed distinct questions or a catalog-only audit. A changed head requires review.
DISTINCT = {
    "ARXM-30037": {842: "06a32668b3f1a5e343b0391530b2e275e3c79a37"},
    "ARXC-30050": {616: "b50eba286932d757aabca1dd71a5a50aa18a1d3b"},
    "ARXC-30042": {998: "fce6ac38b5fe6435b1ad911a01018f41333fdec4"},
    "FORM-21183": {668: "fe5717f107e886fdb7f432897703ef1b64039508"},
}
DISTINCT_WHILE_OPEN = {
    # These audits pin a different printed question, a known theorem, or an
    # unsolved specification without a coincident contribution.
    "FORM-21940": {
        1860: ("f7b2dd44e58b91fee08dd375fbc82e40cec90d28",
               "15 formal-science contributions (FORM-20985 through MATH-10098)"),
    },
    "FORM-21941": {
        1860: ("f7b2dd44e58b91fee08dd375fbc82e40cec90d28",
               "15 formal-science contributions (FORM-20985 through MATH-10098)"),
    },
    "FORM-21841": {
        1858: ("430e8d744d55beed173504f66d1e8b7d9010c362",
               "15 formal-science contributions (FORM-20783 through FORM-21853)"),
    },
    "FORM-21844": {
        1680: ("f433a79583374f327f13a694c80a6bccff5daf22",
               "[Spec audit] 2 source-verified audits (FORM-21844 Hilbert matrix spectrum, "
               "SOC-20819 finite-fuel singular control)"),
    },
    "FORM-21707": {
        1853: ("bc32ff6ea2f4c527977e28d815b1f461dad89212",
               "15 formal-science contributions (FORM-21685 through FORM-21807)"),
    },
    "FORM-21599": {
        1850: ("8052b83c7a1360e9ea33b8daa378c5b46e640fba",
               "15 formal-science contributions (FORM-21535 through FORM-21610)"),
    },
    "FORM-21168": {
        1846: ("95aad68688ac04bb585dc23c9cc3952a1238ab38",
               "15 formal-science contributions (FORM-21153 through FORM-21390)"),
    },
    "FORM-21194": {
        1846: ("95aad68688ac04bb585dc23c9cc3952a1238ab38",
               "15 formal-science contributions (FORM-21153 through FORM-21390)"),
    },
    "FORM-21046": {
        1842: ("2146a7883e0a777775689134b834f8a31a763b14",
               "15 formal-science contributions (FORM-21027 through FORM-21149)"),
    },
    "FORM-21120": {
        1842: ("2146a7883e0a777775689134b834f8a31a763b14",
               "15 formal-science contributions (FORM-21027 through FORM-21149)"),
    },
    "FORM-21135": {
        1842: ("2146a7883e0a777775689134b834f8a31a763b14",
               "15 formal-science contributions (FORM-21027 through FORM-21149)"),
    },
    "FORM-20857": {
        1841: ("a8edbebe45a8a154d7aae249b2fa71cc07e25887",
               "15 formal-science contributions (FORM-20821 through FORM-21025)"),
    },
    "FORM-21010": {
        1841: ("a8edbebe45a8a154d7aae249b2fa71cc07e25887",
               "15 formal-science contributions (FORM-20821 through FORM-21025)"),
    },
    "FORM-21012": {
        1841: ("a8edbebe45a8a154d7aae249b2fa71cc07e25887",
               "15 formal-science contributions (FORM-20821 through FORM-21025)"),
    },
    "FORM-21022": {
        1841: ("a8edbebe45a8a154d7aae249b2fa71cc07e25887",
               "15 formal-science contributions (FORM-20821 through FORM-21025)"),
    },
    "FORM-20258": {
        1803: ("a26bca4cf4e03e170ada404dd20df732ba5dce03",
               "15 formal-science contributions (FORM-20064 through FORM-20394)"),
    },
    "ARXC-30147": {
        1451: ("26fbf340c2c83a316913d46ee59ed7c661cb05e7",
               "[ARXC-30147] Solution: Disproof of the complete continuous graph chromatic "
               "conjecture with exact sqrt 2 min..."),
        949: ("d118ccf4ece8de21a17f6dd12032f25327f35fa2",
              "[ARXC-30147] Sharp unit-radius packing and covering gaps on continuous graphs"),
        482: ("ee535bdb4c9645c65a128cb58e1fa976a3afa79a",
              "[ARXC-30147] Dead end: grid search on K4 metric graph gives unstable lower bounds"),
    },
    "FORM-20701": {
        957: ("7bf657b79dd75d3b61926c3b4c5773edd0536cb5",
              "[FORM-20701] Bound triangle pages and reduce cycle-book labeling to exact cover"),
    },
    "ARXC-30060": {
        1252: ("f0ad10a3fa859cd9c26e8d94bfbc1d584c9f5d11",
               "[Catalog Hygiene] 2 source-verified spec audits (ARXC-30020..ARXC-30060)"),
    },
    "ARXC-30055": {
        750: ("20180dbe3937aefe9e8139462e0500cf2392a4f4",
              "[ARXC-30055] Solution: Lean 4 refutation of signed spectral radius problem (B_m, m >= 29)"),
    },
    "ARXC-30114": {
        992: ("88e2511b33b64294b47ed00f502b3b01f53e9e62",
              "[ARXC-30114] Spec audit: truncated abstract, misfiled taxonomy, "
              "and translucent automata problems solved in arXiv:2606.26683v1"),
    },
    "ARXM-30044": {
        1260: ("cfef71645d659f00dd88b9b06dbf6ebd254dbf86",
               "[ARXM-30044] Solution: Lean 4 proof of Problem 5 "
               "(distal homeomorphism groups are pointwise left bounded)"),
    },
    "ARXC-30100": {
        1436: ("9b533f1ea6a44fe27f1d0cf3add6196c78952f0e",
               "[ARXC-30100] Solution: Solves Open Problem 43 (Section 5.14, Optimal Derivation Bounds for Length-Preservin..."),
        1335: ("2cc8e01210134b56c7b0721545b59110e55939b0",
               "[ARXC-30100] Solution: Lean 4 proof of sharp Turan-number bound t_r(n) "
               "for oriented adjacent swaps (Open Problem 43)"),
        1347: ("0cf8df7094efc2bcf44651f3d4370efa5ccb39e3",
               "ARXC-30100: Lean 4.36.0 solution — undecidability of confluence modulo "
               "a single commutation rule (Open Problem 42 / Problem 18(1))"),
    },
}
DISTINCT_ISSUES = {
    "FORM-20701": {
        4: ("Catalogue audit: 196 'open' entries whose source paper already resolves them",
            "2026-11-30T02:27:37Z", "f36a302588decd090d7cd8d6081765c74ac16ccd4644a5cc80d419193ea5e94a"),
    },
}
DISTINCT_MERGED_AUDITS = {
    "FORM-21786": {
        721: ("3fda278fb1f63378a5c79a836ebae11b2c8c2f55",
              "3f714724e1dd93a1717bee0b4cb2ebc79c72fdf8"),
    },
}
KNOWN_MAIN_FILES = {
    "FORM-21786": {"submissions/solutions/FORM-21786/unbowedgod-spec-audit-palintiple-carry-converse.json"},
    "FORM-21183": {"submissions/solutions/FORM-21183/unbowedgod-spec-audit-carmichael-collection.json"},
}


class GitHubError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise ValueError(message)


def api(route, *, params=None, paginate=False, raw=False, payload=None, missing=False):
    if params:
        route += "?" + urlencode(params)
    args = ["gh", "api", "--hostname", "github.com", route]
    if paginate:
        args += ["--paginate"]
    if raw:
        args += ["-H", "Accept: application/vnd.github.raw+json"]
    if payload is not None:
        args += ["--method", "POST", "--input", "-"]
    command = subprocess.run(args, input=json.dumps(payload) if payload is not None else None,
                             encoding="utf-8", capture_output=True)
    if command.returncode:
        if missing and re.search(r"\bHTTP 404\b", command.stderr):
            return None
        raise GitHubError(f"{route}: {command.stderr.strip() or command.stdout.strip()}")
    if paginate:
        pages = []
        decoder = json.JSONDecoder()
        remaining = command.stdout.lstrip()
        while remaining:
            page, end = decoder.raw_decode(remaining)
            pages.append(page)
            remaining = remaining[end:].lstrip()
        return pages
    return command.stdout if raw else json.loads(command.stdout)


def canonical_body(body):
    # GitHub may normalize line endings or omit the closing newline.
    return (body or "").replace("\r\n", "\n").rstrip("\n")


def copy_block(page, heading, language):
    match = re.search(rf"(?m)^## {re.escape(heading)}\n\n(~{{3,}}){language}\n(.*?)^\1$",
                      page, flags=re.DOTALL)
    require(match is not None, f"Missing reviewed {heading} block")
    return match[2]


def form_text(item):
    page = api(f"repos/{FORK}/contents/{item.form}", params={"ref": item.forms_revision}, raw=True)
    title = copy_block(page, "Title", "text").rstrip("\n")
    body = copy_block(page, "Description", "markdown")
    require(title.startswith(f"[{item.pid}] Solution: ") and "\n" not in title
            and page.startswith(f"# {title}\n"), "Form title or problem changed")
    require(body.startswith("## Contribution\n")
            and f"- **Problem:** {item.pid}\n" in body
            and f"- **Submission file:** {item.record}\n" in body
            and "- **Type:** solution\n" in body
            and body.endswith(f"Credited contributor @{OWNER}.\n"), "Form contribution changed")
    link = re.search(r"(?m)^\*\*\[Open the prefilled GitHub form\]\(([^\n]+)\)\*\*$", page)
    require(link is not None, "Form compare URL missing")
    compare = urlsplit(link[1])
    expected = f"/{UPSTREAM}/compare/main...{OWNER}:unsolved-science:{item.branch}"
    require(compare.scheme == "https" and compare.netloc == "github.com" and compare.path == expected
            and not compare.fragment, "Form points to a different GitHub target")
    require(parse_qs(compare.query, strict_parsing=True) ==
            {"expand": ["1"], "title": [title], "body": [body]}, "Form URL does not round-trip")
    require(f"https://github.com/{FORK}/blob/{item.head}/{item.record}" in page,
            "Form evidence points to a different revision")
    return title, body


def assert_main():
    remote = api(f"repos/{UPSTREAM}/git/ref/heads/main")
    require(remote["object"]["sha"] == BASE, "Upstream main moved. Have the setup rechecked before opening.")


def assert_head(item):
    branch = quote(item.branch, safe="")
    remote = api(f"repos/{FORK}/branches/{branch}")
    require(remote["commit"]["sha"] == item.head, f"{item.branch} moved from its reviewed head")


def assert_compare(item):
    cmp = api(f"repos/{UPSTREAM}/compare/main...{OWNER}:{item.branch}")
    require(cmp["base_commit"]["sha"] == cmp["merge_base_commit"]["sha"] == BASE,
            "Reviewed merge base changed")
    require(cmp["commits"] and cmp["commits"][-1]["sha"] == item.head,
            "Comparison has a different head")
    require({row["filename"]: row["status"] for row in cmp["files"]} == item.files,
            "Comparison has unexpected file changes")
    record = api(f"repos/{FORK}/contents/{item.record}", params={"ref": item.head}, raw=True)
    record = json.loads(record)
    require((record["problem_id"], record["contribution_type"], record["github_handle"])
            == (item.pid, "solution", OWNER), "Submission record does not match the reviewed contribution")


def required_workflows(item):
    workflows = ["verify-pr.yml"]
    if any(file.endswith(".lean") for file in item.files):
        workflows.append("lean-verify.yml")
    return workflows


def pending_check(item):
    for workflow in required_workflows(item):
        latest = api(f"repos/{FORK}/actions/workflows/{workflow}/runs", params={
            "head_sha": item.head, "branch": item.branch, "per_page": 1,
        })["workflow_runs"]
        if not latest:
            return f"{workflow} has no run for the reviewed commit"
        run = latest[0]
        require(run["head_sha"] == item.head and run["head_branch"] == item.branch
                and run["path"] == f".github/workflows/{workflow}",
                f"Wrong exact head for {workflow} check")
        if run["status"] != "completed" or run["conclusion"] != "success":
            return f"{workflow} {run['conclusion'] or run['status']} ({run['html_url']})"
    return None


def existing(item):
    return [pull for page in api(f"repos/{UPSTREAM}/pulls", paginate=True,
                                 params={"state": "all", "head": f"{OWNER}:{item.branch}", "per_page": 100})
            for pull in page]


def active_lease(issue):
    labels = {label["name"] for label in issue["labels"]}
    if "lease" not in labels or issue["state"] != "open" or issue["user"]["login"] == OWNER:
        return False
    match = re.search(r"```json\s*(.*?)\s*```", issue.get("body") or "", re.DOTALL)
    if match:
        try:
            timestamp = json.loads(match[1])["expires_at"]
            return datetime.fromisoformat(timestamp.replace("Z", "+00:00")) > datetime.now(timezone.utc)
        except (KeyError, TypeError, ValueError, AttributeError):
            pass
    return True


def reviewed_open_claims(item):
    allowed, changed = set(), []
    for number, (head, title) in DISTINCT_WHILE_OPEN.get(item.pid, {}).items():
        pr = api(f"repos/{UPSTREAM}/pulls/{number}")
        if (pr["state"] == "open" and not pr["merged"] and pr["head"]["sha"] == head
                and pr["title"] == title):
            allowed.add(number)
        else:
            changed.append(f"reviewed PR #{number} has changed")
    return allowed, changed


def existing_claims(item):
    token = re.compile(rf"(?<![A-Z0-9]){re.escape(item.pid)}(?![0-9])", re.I)
    route = f"repos/{UPSTREAM}/contents/submissions/solutions/{item.pid}"
    contents = api(route, params={"ref": BASE}, missing=True) or []
    unknown_records = {
        row["path"] for row in contents if row["type"] == "file"
        and row["path"].endswith(".json")
    } - KNOWN_MAIN_FILES.get(item.pid, set())
    require(not unknown_records, f"Unexpected claims on upstream main: {sorted(unknown_records)}")
    matches = []
    for kind in ("pull-request", "issue"):
        search = api("search/issues", params={
            "q": f'repo:{UPSTREAM} is:{kind} "{item.pid}" in:title,body', "per_page": 100,
        })
        require(not search["incomplete_results"] and search["total_count"] <= len(search["items"]),
                "GitHub returned incomplete prior-claim results")
        matches.extend(search["items"])
    allowed, overlaps = reviewed_open_claims(item)
    for number, (head, merge) in DISTINCT_MERGED_AUDITS.get(item.pid, {}).items():
        pr = api(f"repos/{UPSTREAM}/pulls/{number}")
        if (pr["state"] == "closed" and pr["merged"] and pr["head"]["sha"] == head
                and pr["merge_commit_sha"] == merge):
            allowed.add(number)
        else:
            overlaps.append(f"reviewed audit PR #{number} has changed")
    reviewed_issues = DISTINCT_ISSUES.get(item.pid, {})
    for number, (title, updated, body_hash) in reviewed_issues.items():
        issue = api(f"repos/{UPSTREAM}/issues/{number}")
        actual_hash = hashlib.sha256((issue.get("body") or "").encode()).hexdigest()
        if (issue["state"], issue["title"], issue["updated_at"], actual_hash) != (
                "open", title, updated, body_hash):
            overlaps.append(f"reviewed catalog issue #{number} has changed")
    for match in matches:
        if not token.search(f"{match['title']}\n{match.get('body') or ''}"):
            continue
        number = match["number"]
        if "pull_request" in match:
            if number in allowed:
                continue
            reviewed_head = DISTINCT.get(item.pid, {}).get(number)
            if reviewed_head and api(f"repos/{UPSTREAM}/pulls/{number}")["head"]["sha"] == reviewed_head:
                continue
            overlaps.append(f"PR #{number}")
        elif number in reviewed_issues:
            continue
        elif active_lease(match):
            overlaps.append(f"active lease #{number}")
        elif "lease" not in {label["name"] for label in match["labels"]}:
            overlaps.append(f"issue #{number}")
    # Leases can be absent from the search index for a short time.
    open_leases = api(f"repos/{UPSTREAM}/issues", paginate=True,
                      params={"state": "open", "labels": "lease", "per_page": 100})
    for page in open_leases:
        for issue in page:
            if token.search(issue["title"]) and active_lease(issue):
                overlaps.append(f"active lease #{issue['number']}")
    return sorted(set(overlaps))


def open_pr(item, title, body):
    # Re-read the base and head immediately before creating the pull request.
    assert_main()
    assert_head(item)
    if already := existing(item):
        return f"SKIP already submitted {already[0]['html_url']}"
    if overlaps := existing_claims(item):
        return f"SKIP possible overlap ({', '.join(overlaps)})"
    try:
        created = api(f"repos/{UPSTREAM}/pulls", payload={
            "head": f"{OWNER}:{item.branch}", "base": "main", "title": title, "body": body,
        })
    except GitHubError as error:
        if "HTTP 422" in str(error) and (already := existing(item)):
            return f"SKIP already submitted {already[0]['html_url']}"
        raise
    number = created["number"]
    saved = api(f"repos/{UPSTREAM}/pulls/{number}")
    require(saved["user"]["login"] == OWNER and saved["head"]["ref"] == item.branch
            and saved["head"]["sha"] == item.head and saved["head"]["repo"]["full_name"] == FORK
            and saved["base"]["ref"] == "main" and saved["base"]["sha"] == BASE
            and saved["base"]["repo"]["full_name"] == UPSTREAM and saved["title"] == title
            and canonical_body(saved["body"]) == canonical_body(body),
            f"PR #{number} was created but round-trip verification failed: {saved['html_url']}")
    return f"OPENED {saved['html_url']}"


def process(item, apply):
    if already := existing(item):
        return f"SKIP already submitted {already[0]['html_url']}"
    assert_head(item)
    assert_compare(item)
    title, body = form_text(item)
    if overlaps := existing_claims(item):
        return f"SKIP possible overlap ({', '.join(overlaps)})"
    if pending := pending_check(item):
        return f"SKIP waiting for successful checks: {pending}"
    notice = ""
    if item.pid in DISTINCT_WHILE_OPEN:
        numbers = ", ".join(f"#{number}" for number in DISTINCT_WHILE_OPEN[item.pid])
        notice = f" (shares a catalog ID with {numbers}. Maintainer decides credit.)"
    if not apply:
        return f"READY {item.head[:12]} {title}{notice}"
    return open_pr(item, title, body) + notice


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="open the approved pull requests")
    parser.add_argument("problem_ids", nargs="*", metavar="ID", help="subset of the reviewed IDs")
    options = parser.parse_args()
    ids = {item.pid for item in READY}
    if invalid := set(options.problem_ids) - ids:
        parser.error(f"unreviewed problem ID(s): {', '.join(sorted(invalid))}")
    print("Apply enabled. Creating pull requests only." if options.apply else "Dry run. No pull requests will be created.", flush=True)
    require(api("user")["login"] == OWNER, f"Authenticate GitHub CLI as @{OWNER}")
    assert_main()
    failed = False
    for item in READY:
        if options.problem_ids and item.pid not in options.problem_ids:
            continue
        try:
            print(f"{item.pid} {process(item, options.apply)}", flush=True)
        except (GitHubError, ValueError) as error:
            print(f"{item.pid} ERROR {error}", file=sys.stderr, flush=True)
            failed = True
            if options.apply:
                break
    return int(failed)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (GitHubError, ValueError, OSError) as error:
        sys.exit(str(error))
