RUNTIME RECOVERY AFTER EXECUTION-ENVIRONMENT RESET

These records document restoration of the exact pinned toolchains, dependency
source revisions, and official Mathlib cache, along with subsequent worker and
audit-harness repairs. Authoritative final proof-build and audit results are in
the separate pass3 gate records. The initial failed aggregate audit and its
successful repair are preserved here without claiming that the first run passed.

Both official Lean release archives were checked against the SHA-256 digests
published in their GitHub release metadata before extraction. All runtime,
dependency build, and download-cache bytes reside on task-owned disk paths.
No proof source, pinned lakefile, manifest, or toolchain pin was changed here.

The initial root cache attempt failed because the shallow dependency checkout
lacked ProofWidgets' exact release tag. The matching published tags were fetched
and checked against the unchanged pinned commits; the ordinary cache command
then succeeded. The initial diagnostic is retained, rather than mislabeled as
a proof failure. No source, trace, proof setting, or gate was bypassed.

Serialized launchers use the normal pinned Lake and exact Lean executable.
Native flock permits only one Lean compiler invocation at a time across the two
versions. The initial worker used -j1; a recorded later update used -j2 while
retaining the single-process lock. Read-only import-artifact warm-up and compiler
telemetry were also added; their exact changes are recorded in the worker-update
receipts and diffs. LEAN_SYSROOT points to a virtual installation whose libraries
are symlinks to the unchanged official runtime. No kernel-checking or
proof-placeholder option is enabled.

Archived text logs have only terminal ANSI formatting, line endings and trailing
whitespace normalized.
log-provenance.json records both original and archived hashes and actual exit
codes. Compilers, binaries, caches, release archives and credentials are not
included in this evidence directory.
