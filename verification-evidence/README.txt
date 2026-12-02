ARCHIVED-EDITION DELIVERY

These records belong to the separate 582-file proof snapshot for paper/UV.tex.
The combined branch builds and audits the archived and expanded modules together.
See the GitHub Actions run for the commit being used for its integrated results.

CURRENT PASS3 VERIFICATION EVIDENCE

Both pinned builds and both transitive axiom audits passed on the current source.
Root: 4,014 public theorem/lemma declarations and 8,380 compiled UV declarations.
New since the 2,510-theorem baseline: 1,504 public proofs in 219 modules.
Jordan: 258 public proofs, 493 UV and 7,477 imported Schoenflies declarations.
Only propext, Classical.choice and Quot.sound occur as transitive axioms.

Current records are under pass3/:
  run-summary.json — pins, source hash, counts, theorem manifest and precise limits;
  gate-results.json — actual commands, exit codes, elapsed times and log hashes;
  module-hashes.json — exact new Lean source hashes;
  coverage-review.json — equation and adjacent-scope integration;
  root-axioms.log / jordan-axioms.log — actual complete namespace audits;
  external-os-contract-review.json / external-crossing-review.json — exact open dependencies;
  tracked-scope-completeness.log — expected incomplete result, not a failed proof build.

All 230 covered labeled displays and 94 covered unnumbered displays resolve to
compiled proof references. Definitions and explicit physical assumptions are not proof successes.
The full manuscript remains incomplete: two external theorem dependencies and two wording/convention
issues retain explicit records. Overlapping inventories are not added together.

The top-level historical logs below remain unchanged as evidence for the preceding delivered pass.
They must not be mistaken for the latest source counts. The archive omits compilers and build caches.

HISTORICAL PASS2 RECORD

EXPANDED VERIFICATION EVIDENCE — 2026-12-01

Both complete pinned project builds and complete transitive axiom audits passed.

Root: Lean 4.24.0; 2,510 public theorems/lemmas; 5,480 compiled UV declarations;
3,639 build jobs. This pass adds 223 public declarations in 23 modules to the
preceding delivered 2,287-declaration root inventory.

Jordan companion: independently pinned Lean 4.32.2; 258 public theorems/lemmas;
493 UV declarations; 7,477 imported Schoenflies declarations; mandatory
Schoenflies.squareExtension anchor; 3,618 build jobs.

The only observed transitive axioms are propext, Classical.choice and Quot.sound.
The two proof environments are compiled and audited separately. Compiler-log
trailing whitespace is normalized so the distributed patches are clean.

root-build.log / jordan-build.log record the integrated builds.
root-axioms.log / jordan-axioms.log record the complete transitive audits.
The *-audit-command.log files record the successful Python gate invocations.
jordan-port-provenance.log verifies all 31 ported hashes and the current roots.
source-inventories.log combines the named, four-target and equation inventories.
equation-inventory.log additionally records compiled resolution of all 488 root
and one Jordan references. Their individual Lean logs are retained as
root-equation-references.log and jordan-equation-references.log.

The complete source ledger has 326 equation labels: 147 covered, 93 definitions
or hypotheses, 24 conditional-scope entries and 62 gaps. The 36 adjacent findings
contain 33 gaps and three conditional entries, with some overlapping obligations.
These classifications do NOT claim that all manuscript mathematics is verified.

named-scope-review.json records the independent full-statement review of all 45
named mathematical results. Two explicit physical assumptions and one definition
remain outside that theorem count. equation-checker-negative-tests.log records
seven meaningful malformed-ledger rejection cases.

run-summary.json records exact pins, successful command exit codes, source and
module hashes, the 23-module/223-declaration manifest, and all coverage counts.
Counts are public declarations, not independent source findings. These logs
record this run; future validation requires rerunning the actual gates.

Run bash scripts/verify_all.sh after preparing the pinned dependencies described
in README.md. The archive omits build caches, toolchains and compiled artifacts.
