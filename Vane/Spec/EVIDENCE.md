# Core v0 device evidence

Device runs that compare the core machine model (`Vane/Spec/Machine.lean`, run with
`vane sim-hwx`) against real hardware (`vane-runner run --output-out`), byte for byte.
Rows are added by the hardware side. Each row records the SHA-256 of `Vane/Spec/Machine.lean`
the run was checked against; `lean-guard evidence` fails when any row's SHA-256 differs from
the current file, so changing the model invalidates its evidence.

| Spec file SHA-256 | Suite | Device | Kernel | Result |
| --- | --- | --- | --- | --- |
| `c3435c4ce4498437fe96b6a0d5ab0c913bd620e60e23d517dad34af3ea97f465` | PE `abs`/`square`, 12 shapes (`1x1x1` to `16x64x64`, `W` up to 4096, `C` up to 512), random and edge-value inputs, 48 programs; every tiling `k = 9` direct, staged and smaller `k` not exercised | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 48/48 byte-identical (probe of 2026-11-29) |
| `c3435c4ce4498437fe96b6a0d5ab0c913bd620e60e23d517dad34af3ea97f465` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 48/48 byte-identical (probe of 2026-11-29) |
| `c3435c4ce4498437fe96b6a0d5ab0c913bd620e60e23d517dad34af3ea97f465` | PE `abs`/`square`, 10 shapes with `C` from 300 to 30000 (`4000x1x512` to `30000x2x65`), chosen so the default chooser picks `k = 5`, `6`, `7`, `8` and `9`, with tile height equal to `H` and below `H`; random and edge-value inputs, 40 programs; all direct, staged and override tilings not exercised | M4 Air (H16) | `7.3.0-air-m4-dc7718206cdb` | 40/40 byte-identical (probe of 2026-11-29) |
| `c3435c4ce4498437fe96b6a0d5ab0c913bd620e60e23d517dad34af3ea97f465` | same suite compiled for H17 | M5 Air (H17) | `7.3.0-air-m5-eb6d9ec180e8` | 40/40 byte-identical (probe of 2026-11-29) |
