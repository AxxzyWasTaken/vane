# Core v0 device evidence

Device runs that compare the core machine model (`Vane/Spec/Machine.lean`, run with
`vane sim-hwx`) against real hardware (`vane-runner run --output-out`), byte for byte.
Rows are added by the hardware side. Each row records the SHA-256 of `Vane/Spec/Machine.lean`
the run was checked against; `lean-guard evidence` fails when any row's SHA-256 differs from
the current file, so changing the model invalidates its evidence.

| Spec file SHA-256 | Suite | Device | Kernel | Result |
| --- | --- | --- | --- | --- |
