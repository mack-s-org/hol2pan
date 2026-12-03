# Contributing to HOL2Pan

Start with a short HOL equation, the expected Pancake result and the exact theorem that should hold. Name the HOL4 and CakeML revisions. For a defect, include a reproducer and the first failing proof goal. Use synthetic data.

For a new construct, add its encoding and evaluation rule, route the typed term through the translator, and include a positive example and a failing control. Submit the source, generated theorem statement and the output of `make verify`. Keep hypotheses, oracle tags, operand widths and helper lookups visible. Document inputs the change rejects. Cite and preserve notices on any adapted material.

Reviewers should check the body term, the HOL constant on the result side, and the satisfiability of the premises. Contributors must have authority to submit their changes. The release reviewer records the license decision before accepting external contributions.

## Repository settings for the first public version

Protect the default branch. Require a reviewed pull request and the fresh proof replay job. Disable force pushes and branch deletion. Require a separate reviewer for release archives, citations, license changes and changes to theorem contracts. Record the approved commit and archive SHA-256 in the release record. Apply these settings after the owner authorizes a hosting destination.
