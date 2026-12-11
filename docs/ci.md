# Continuous integration

The CI layout borrows the useful separation of concerns from ArkLib, VCVio, and leanth while
keeping only checks justified by leanerVM's current Lean-only surface.

| Workflow | Responsibility | Branch-protection status |
| --- | --- | --- |
| `CI` | Build with the Actions and Mathlib caches, run the Lake test driver, audit production and test axiom dependencies with a negative control, and elaborate the test root with warnings as errors | Required |
| `Repository policy` | Audit Lean trust markers and repository hygiene, and exercise planted policy violations | Required |
| `Imports and layers` | Keep the aggregate import complete and enforce the architecture DAG | Required |
| `Documentation integrity` | Reject broken or unsafe local Markdown links | Required |
| `Build timing` | Measure clean build, warm build, and test-path wall time | Informational |
| `Executables` | Build `leanervm-verify`, `leanervm-prove` and `leanervm-witgen`, run the verifier on the Rust proof and the committed vector with their mutations, regenerate the vector, run the prover's log, tamper, relation and sentinel checks and the guarded prover from an execution, and run the witness generator on the Rust executions | Informational |
| `PR summary` | Post an automated summary using policy from the trusted base revision | Informational |
| `PR review` | Run a member-triggered `/review` pass | Informational |
| `Upstream drift` | Report newer Lean and tracked library releases each week | Informational |
| `Owned Lean artifact audit (Mumbai launcher)` | Manually select a Mumbai source ref and one of six packages, build its configured targets, run source-owner controls, audit declarations, and upload the report | Manual, informational |

The manual audit uses `.github/workflows/artifact-audit.yml` on both branches, with different
contents: default `main` provides the launcher and `mumbai` provides the worker workflow and
auditor implementation. Dispatch the launcher with `--ref main`; its `source_ref` input selects
the Mumbai ref or full commit to check out before toolchain setup. Both companion changes must
be installed before a useful run. The selected ref must contain the worker scripts and the
chosen package. This optional lane does not replace the required main checks or establish that
all six packages have been audited.

Configure branch protection with the four required checks above after publishing the
repository. Do not make timing a merge gate: hosted-runner timings are noisy and the retained
JSONL and logs are evidence for trends, not deterministic pass/fail thresholds. This initial
workflow reports the current run; exact-base comparisons and PR comments can be enabled once
the new repository has a useful history of successful main-branch timing artifacts.

`PR summary` and `PR review` require an `OPENROUTER_KEY` Actions secret. Summary uses
`pull_request_target` without checking out or executing pull-request code. Review is restricted
to `/review` comments from owners, members, and collaborators; it may inspect pull-request code,
so only trusted members should invoke it on an untrusted fork.

Project releases are milestone-driven. A Lean toolchain update is an ordinary reviewed dependency
change and does not create or move a release tag. Release automation should be introduced only
when the project has a concrete milestone release process to automate.

Workflows have read-only repository contents unless they must post pull-request output.

`CI` and `Build timing` allow 60 minutes on a hosted runner. A cold build of the protocol layer,
without the Actions cache, takes about 25 minutes, and `lake test` about 6 more; both grow with
the executable verifier and the theorems above it.

`Executables` runs the checks that live in compiled executables rather than in `lake test`: most
of the verifier's mutations, the test vector, the extractor on the honest prover's log, the
proof of a statement with no execution, the guarded prover from an execution
(`leanervm-prove execution`, about 90 s), and `leanervm-witgen --gen` on the Rust executions of
`tests/vectors/executions/` (the decided hypotheses, and the generator's table heights against the
Rust's, about 10 s). These two steps run under `timeout` (900 s and 300 s), so that a large
slowdown of the prover or the generator fails the job instead of passing unnoticed.
`leanervm-witgen`'s source is elaborated by no default target, so this job is the only one that
builds it. Linking an executable compiles every transitive module, Mathlib's included, to C and
then to objects, so the job allows 180 minutes. It is not a merge
gate while its cost is measured; a failure is still a failed check of the claims these
executables witness, and is fixed, not ignored.

Native/FFI isolation, CUDA, generated-blueprint, and VM-runtime benchmark jobs are deliberately
absent. Add each only alongside the artifact it protects. Runtime benchmarks should follow the
contract in [../bench/README.md](../bench/README.md).
