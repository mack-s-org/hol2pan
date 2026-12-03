# License recommendation and ownership review

**G0 is BLOCKED.** The source repository supplied a BSD-3-Clause license
with copyright “2026, hol2pan contributors”. The candidate preserves the
original notice, conditions and disclaimer. Its SHA-256 is
`e9e57f34b14f40d0331f1057d9bbb68cb62521b4b838796f6ef39ca914c50344`.
The owner has reserved approval of distribution. This review records no
decision on licensing the new material.

## Recommendation for this source distribution

| Option for the project's own material | Effect on this candidate |
|---|---|
| **BSD-3-Clause (recommended)** | Continues the license already present in the input. Requires preservation of notices and the disclaimer in source or accompanying binary materials. Restricts use of contributor names for endorsements. Its obligations fit the existing HOL2Pan notice and the main HOL4 and CakeML notices. [License text](https://opensource.org/license/bsd-3-clause) |
| MIT | Provides a short permissive license for owned contributions. Requires the copyright and permission notice on copies or substantial portions. Applying MIT to new files would leave original BSD obligations in place and introduce a second license to track. [License text](https://opensource.org/license/MIT) |
| Apache-2.0 | Includes an express contributor patent grant and a patent-litigation termination condition. Its redistribution terms cover changed files, retained notices and any applicable NOTICE text. This would require contributor authority for the rights granted and a separate accounting for retained BSD material. [License, §§3–4](https://www.apache.org/licenses/LICENSE-2.0) |

Project-level license selection can cover only rights the contributors or
authorized rightsholders control. Running an external compiler does not by
itself identify the license of every input, generated artifact or bundled
runtime. The proposed artifact is a **source archive**. A distributed image,
heap, executable or generated program would need its own inventory, including
input licenses, any copied code and the actual toolchain/runtime contents. A
Docker build recipe and a redistributable container image are different
artifacts.

## Provenance and review evidence

The imported sources come from the HOL2Pan development tree at
`7762c1bc652b4fe4d0f8fa8eb558508ec3f3e0ed`. The two earlier core theories
and checker entered that history at `b91514b3ca48069d9c9c25e15b8a71887bb907c5`.
The extended translator and the V2Core and Arena theories entered at
`2a0464ffcdcc3770f8bd9deeb211f50a14ff494c`. The root license originated
at `11f9bb5e1f8c2076e7a844f6e3f096fcf48ffc5c`. The source extraction
omits historical Git objects and uses these IDs to preserve provenance.

The review inspected the source tree, historical commits, author metadata,
tracked file paths and original license. The seven reachable commits list two
author identities. Commit authorship and a copyright notice alone cannot
establish title or an employer's rights. No rights assignment, employment
agreement, third-party clearance or publication authorization was presented
for review. Personal contact details and historical Git objects are outside
the release.

The reviewed theories import named upstream theories and use their public
constants and tactics. A copy-detection check compared the six input SML files
(through section 9 of the translator) against tracked `.sml`, `.sig` and
`.ML` files in the pinned HOL4 and CakeML checkouts and the originating Forge
checkout. It compared all windows of five consecutive nonblank lines after
collapsing whitespace, with a minimum of 100 characters per window. It found
zero equal windows in 4,052 HOL4 files, 1,149 CakeML files and 100 Forge
files. This test misses shorter passages, edited copies and material outside
those checkouts. Preserve any further notices identified by contributors.
The exact top-level upstream notices accompany the source. [Upstream inventory](../third_party/README.md)

## Required ownership decision

Before publication, an authorized reviewer must identify the owners of the
imported and newly written files, confirm any employee or contractor rights,
clear third-party or Forge-derived contributions for this scope, confirm
notice placement, and record the approved license and distribution decision
against the reviewed archive digest. Distribute new artifacts only after reviewing
their actual contents and terms.
