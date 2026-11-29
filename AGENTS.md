# Agent and contributor rules: vane

**Rulebook:** follow the Aurora Silicon rulebook, https://github.com/aurora-silicon/agent-guidelines/blob/main/AGENTS.md. It applies to every agent and contributor, whoever runs them. This file adds the repo specifics.

## Repo notes

- Default branch: `main`. Open pull requests against it from `feat/`, `fix/`, `chore/`, or `wip/` branches.
- Reviews and merges: Core and repo code owners (https://github.com/aurora-silicon/agent-guidelines/blob/main/policy/access-tiers.md).
- License: MIT (`LICENSE`).

## Build and test

```sh
nix flake check
nix build .#vane .#vane-runner .#vane-runner-arm64
```

`nixpkgs` is pinned in `flake.lock`; update it deliberately with `nix flake update`, in its own commit.

`nix flake check` runs:

- `lean-tests`: `vane-test`, including the cross-target smoke matrix over `Target.all` and the boundary points of `PeSupported` (`Test/CorePe.lean`: for each conjunct of the domain, a shape where it holds with equality and the next one, with the expected answer of both `PeSupported` and `compilePe`).
- `proof-audit`: `vane-audit` loads the compiled `.olean`s and checks that every `Vane.*` constant uses only `propext`, `Classical.choice` and `Quot.sound`, declares no `axiom`, `unsafe`, `implemented_by` or `extern`, that `Vane.Proofs` still has at least 1460 theorems, and that each named result in `requiredResults` (`Test/Audit.lean`; entries `Vane.Proofs.Core.core_v0`, `Vane.Proofs.Core.core_pe`, and `Vane.Proofs.Core.s_pe_unfolded` and `Vane.Proofs.Core.t_pe_unfolded`, whose expected types are the bodies of `S_pe` and `T_pe` written out in the audit) is a theorem reachable from `Vane.lean` with exactly its expected type; `cmd/lean-guard` runs `selftest` and `forbidden` to reject `sorry`, `admit`, `native_decide`, `implemented_by`, `bv_decide`, `unsafe`, `skipKernelTC` and `extern` in Lean code; and `leanchecker Vane Vane.Proofs` replays every declaration through the Lean kernel.
- `tcb-check`: `cmd/lean-guard` (`tcb`) keeps the import closure of `Vane/Verify.lean` inside `Vane.Binary`, `Vane.TaskStream`, `Vane.Hwx`, `Vane.Register` and `Vane.Reach`; `cmd/lean-guard` (`evidence`) fails when a row of `Vane/Spec/EVIDENCE.md` records a SHA-256 other than that of the current `Vane/Spec/Machine.lean`, or when the ledger has no rows; `cmd/lean-guard` (`pins`) fails when a file under `Vane/Spec/` (the Lean files and the evidence ledger `EVIDENCE.md`) differs from its SHA-256 in `spec-pins.sha256`, is missing from that table, or is named there but does not exist. A spec change is two edits: the file and its pin (`sha256sum Vane/Spec/*`); adding, removing or rewording an evidence row is a spec change in this sense.
- `go-lint`: `gofmt`, `go vet`, and no `require` in `go.mod` / no `go.sum`.
- `go-tests`: `go test -race -v ./...` against the built `vane`.

Lean warnings are errors (`moreLeanArgs` in `lakefile.toml`).

Without Nix (Lean 4 + Go 1.22+):

```sh
lake build && lake exe vane-test
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit
LEAN_PATH=.lake/build/lib/lean leanchecker Vane Vane.Proofs
go run ./cmd/lean-guard selftest && go run ./cmd/lean-guard forbidden . && go run ./cmd/lean-guard tcb . && go run ./cmd/lean-guard evidence . && go run ./cmd/lean-guard pins .
gofmt -l . && go vet ./... && go test -race -v ./...
```

Every commit in a pull request needs a `Signed-off-by: Name <email>` trailer (`git commit -s`); the `dco` CI job checks it.

## Repo specifics

- `Vane/Verify.lean` is the independent static safety verifier (TCB); keep it independent from lowering/codegen/quantization/frontend modules (`Vane/Conv.lean`, `Vane/Graph.lean`, `Vane/Program.lean`, `Vane/Quant.lean`, `Vane/Frontend/`).
- All ONNX and SafeTensors compilation and lowering (`vane compile-onnx`, `vane inspect-safetensors`) lives in Lean 4 (`Vane/Frontend/`); `cmd/vane-runner` is strictly the device runner and numerical reference/vector harness.
- `Vane/Proofs.lean` must remain kernel-clean with zero `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by` shortcuts.
- Every new verifier rejection rule must ship with both a positive test and a dedicated negative tamper test in `Test/Main.lean`.
- Changes touching HWX emission, register lowering, tiling/legality, `Vane/Verify.lean`, or `cmd/vane-runner` require on-device Linux `accel/ane` verification (with clean `dmesg`) at the PR head SHA.
